/* fiber_pool.c: Dynamic hardware RuntimeCap, warp-cohort natural episode scheduler,
 * per-lane GPU/host retirement streaming, and unified Solve-et-Coagula memory economy.
 * Zero floats, zero signed types, zero fixed-width types, zero bare literals > 1. */
#include "athena/athena.h"
#include "athena/fiber_pool.h"
#include "simplex/field.h"

#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static size_t dec_ten(void) {
    return ((size_t)1 << (1 + 1 + 1)) + 1 + 1;
}

static size_t kib_shift(void) {
    return ((size_t)1 << (1 + 1 + 1)) + 1 + 1; /* 10 */
}

static size_t mib_shift(void) {
    return kib_shift() << 1; /* 20 */
}

static size_t gib_shift(void) {
    return kib_shift() + mib_shift(); /* 30 */
}

static size_t parse_meminfo_kib(const char *line, const char *prefix) {
    size_t plen = strlen(prefix);
    if (strncmp(line, prefix, plen)) return 0;
    const unsigned char *p = (const unsigned char *)line + plen;
    while ((size_t)*p == (size_t)' ' || (size_t)*p == (size_t)'\t') p++;
    size_t v = 0, ten = dec_ten();
    while ((size_t)*p >= (size_t)'0' && (size_t)*p <= (size_t)'9') {
        size_t d = (size_t)*p - (size_t)'0';
        v = hold_sum(hold_product(v, ten, "meminfo"), d, "meminfo");
        p++;
    }
    return v;
}

static size_t host_ram_bytes(void) {
    size_t total_kib = 0, avail_kib = 0;
    FILE *f = fopen("/proc/meminfo", "r");
    if (f) {
        unsigned char raw[(size_t)1 << (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)];
        size_t nr = fread(raw, 1, sizeof raw - 1, f);
        raw[nr] = 0;
        fclose(f);
        const unsigned char *cur = raw;
        while ((size_t)*cur) {
            if (!total_kib) total_kib = parse_meminfo_kib((const char *)cur, "MemTotal:");
            if (!avail_kib) avail_kib = parse_meminfo_kib((const char *)cur, "MemAvailable:");
            while ((size_t)*cur && (size_t)*cur != dec_ten()) cur++;
            if ((size_t)*cur) cur++;
        }
    }
    size_t kib = avail_kib ? avail_kib : total_kib;
    if (!kib) return (size_t)1 << (gib_shift() + (1 << 1)); /* 16 GiB fallback */
    return kib << kib_shift();
}

/* Exact active context depth from usable VRAM allowance (1/16 usable VRAM for at_lanes scratch:
 * 37 words per context across room_past(places) lanes, matching moment.card.c MomentOps layout). */
size_t athena_deep_for(size_t vram_usable, size_t places) {
    if (!places) places = 1;
    size_t lanes = room_past(places);
    size_t words_per_ctx = ((size_t)1 << (1 + 1 + 1 + 1 + 1)) + ((size_t)1 << (1 + 1)) + 1; /* 37 */
    size_t lane_bytes = hold_product(hold_product(lanes, words_per_ctx, "lane bytes"), sizeof(size_t), "lane bytes");
    size_t allowance = vram_usable >> (1 + 1 + 1 + 1);
    size_t most = lane_bytes ? allowance / lane_bytes : 0;
    size_t deep = 1;
    while (room_past(deep + 1 + 1 + 1) + 1 <= most) deep++;
    return deep;
}

RuntimeCap athena_runtime_cap(Card *card, Crew *crew) {
    RuntimeCap rc = {0};
    rc.warp_size = (size_t)1 << (1 + 1 + 1 + 1 + 1); /* 32: CUDA warp invariant */
    rc.crew_cores = crew && crew_size(crew) ? crew_size(crew) : 1;
    rc.host_ram = host_ram_bytes();
    bool has_gpu = card && !card_stands_in(card);
    rc.sm_count = card ? card_processors(card) : 1;
    if (!rc.sm_count) rc.sm_count = 1;

    size_t gib = (size_t)1 << gib_shift();
    if (has_gpu) {
        rc.vram_total = card_total(card);
        rc.vram_spare = card_spare(card);
        /* Leave 1/8 of spare VRAM for driver/desktop/compaction headroom, and at least 2 GiB on >4 GiB GPUs. */
        size_t margin = rc.vram_spare >> (1 + 1 + 1);
        size_t two_gib = gib << 1;
        size_t desktop_cap = rc.vram_total > (gib << (1 + 1)) ? rc.vram_total - two_gib : rc.vram_spare;
        size_t spare_safe = rc.vram_spare > margin ? rc.vram_spare - margin : rc.vram_spare;
        rc.vram_usable = spare_safe < desktop_cap ? spare_safe : desktop_cap;
        if (rc.vram_usable < gib) rc.vram_usable = rc.vram_spare;

        /* Elastic SM x warp concurrency (zero power-of-2 requirement):
         * e.g. RTX 4080 Super (80 SMs) -> places_min=2560, places_opt=2560, places_max=5120;
         * Colab T4 (40 SMs) -> 1280..2560; Colab L4 (58 SMs) -> 1856..3712. */
        size_t sm_warp = hold_product(rc.sm_count, rc.warp_size, "sm warp");
        rc.places_min = sm_warp;
        rc.places_opt = sm_warp;
        rc.places_max = sm_warp << 1;
        /* Ensure even tiny GPUs retain reasonable depth (>= 64). */
        size_t min_deep = (size_t)1 << (1 + 1 + 1 + 1 + 1 + 1);
        while (rc.places_opt > rc.warp_size && athena_deep_for(rc.vram_usable, rc.places_opt) < min_deep)
            rc.places_opt >>= 1;
        if (rc.places_min > rc.places_opt) rc.places_min = rc.places_opt;
        if (rc.places_max < rc.places_opt) rc.places_max = rc.places_opt;
    } else {
        /* CPU stand-in: bound usable working set to half available host RAM. */
        rc.vram_total = rc.host_ram;
        rc.vram_spare = rc.host_ram;
        rc.vram_usable = rc.host_ram >> 1;
        rc.places_min = rc.crew_cores;
        rc.places_opt = rc.crew_cores << (1 + 1);
        rc.places_max = rc.places_opt << 1;
    }

    /* Host budget (3/4 of available RAM, MB) and dual VRAM + Host-RAM vertex budget:
     * 256 B/L0_vtx on GPU (384 B above 4096 lanes) and 512 B/L0_vtx on host across L0+L1+L2+L3
     * + compact peak, so large-RAM machines unlock full VRAM while small-RAM hosts never thrash swap. */
    size_t host_safe = rc.host_ram - (rc.host_ram >> (1 + 1));
    rc.host_budget_mb = host_safe >> mib_shift();
    size_t vtx_vram_b = rc.places_opt <= ((size_t)1 << (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1))
                            ? ((size_t)1 << (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) /* 256 */
                            : (((size_t)1 << (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) + ((size_t)1 << (1 + 1 + 1 + 1 + 1 + 1 + 1))); /* 384 */
    size_t vtx_host_b = (size_t)1 << (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1); /* 512 */
    size_t vb_vram = rc.vram_usable / vtx_vram_b;
    size_t vb_host = host_safe / vtx_host_b;
    rc.vertex_budget = vb_vram < vb_host ? vb_vram : vb_host;
    rc.deep_most = athena_deep_for(rc.vram_usable, rc.places_opt);

    /* Checkpoint segment size decoupled from places^2/2. */
    size_t seg_128m = (size_t)1 << (mib_shift() + (1 + 1 + 1 + 1 + 1 + 1 + 1)); /* 128 MiB */
    size_t seg_32m = seg_128m >> (1 + 1);
    size_t seg_ram = rc.host_ram >> (1 + 1 + 1 + 1 + 1 + 1); /* host_ram / 64 */
    rc.segment_bytes = seg_ram > seg_128m ? seg_128m : (seg_ram < seg_32m ? seg_32m : seg_ram);
    return rc;
}

static bool ep_longer(FiberEpisodeSpan a, FiberEpisodeSpan b) {
    if (a.bucket != b.bucket) return a.bucket > b.bucket;
    if (a.len != b.len) return a.len > b.len;
    return a.start < b.start;
}

static void ep_sort(FiberEpisodeSpan *a, FiberEpisodeSpan *tmp, size_t n) {
    if (n <= 1) return;
    size_t mid = n >> 1;
    ep_sort(a, tmp, mid);
    ep_sort(a + mid, tmp + mid, n - mid);
    size_t i = 0, j = mid, k = 0;
    while (i < mid && j < n) tmp[k++] = ep_longer(a[i], a[j]) ? a[i++] : a[j++];
    while (i < mid) tmp[k++] = a[i++];
    while (j < n) tmp[k++] = a[j++];
    memcpy(a, tmp, n * sizeof *a);
}

/* Modality-agnostic natural record-delimiter discovery when caller provides no explicit line_sym:
 * samples up to 16 evenly spaced 4 KiB slices across the stream, identifies the dominant separator
 * `top`, and selects a terminator symbol (rarely preceded by `top`) whose post-run followers overlap
 * with `top`'s word-starters and whose runs either self-double above chance (paragraph breaks) or
 * scatter widely across word-starters without trailing `top`. Zero ASCII assumptions, zero false positives. */
static size_t discover_line_sym(const unsigned char *buf, size_t bulk) {
    size_t min_sample = (size_t)1 << (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1); /* 512 */
    if (bulk < min_sample) return 0;
    size_t slices = (size_t)1 << (1 + 1 + 1 + 1);                         /* 16 */
    size_t win = (size_t)1 << (kib_shift() + (1 + 1));                    /* 4096 */
    size_t n_chunks = bulk <= slices * win ? 1 : slices;
    size_t octets = (size_t)1 << CHAR_BIT;
    size_t cnt[(size_t)1 << CHAR_BIT] = {0};
    size_t runs[(size_t)1 << CHAR_BIT] = {0};
    size_t dbl[(size_t)1 << CHAR_BIT] = {0};
    size_t pair_top_x[(size_t)1 << CHAR_BIT] = {0};
    size_t pair_x_top[(size_t)1 << CHAR_BIT] = {0};
    size_t pair_x_x[(size_t)1 << CHAR_BIT] = {0};
    size_t after_top[(size_t)1 << CHAR_BIT] = {0};
    size_t before_top[(size_t)1 << CHAR_BIT] = {0};
    size_t tot_ax[(size_t)1 << CHAR_BIT] = {0};
    size_t tot_bx[(size_t)1 << CHAR_BIT] = {0};
    size_t total = 0, tot_at = 0, tot_bt = 0;
    for (size_t s = 0; s < n_chunks; s++) {
        size_t off = n_chunks == 1 ? 0 : (s * (bulk - win)) / (n_chunks - 1);
        size_t len = n_chunks == 1 ? bulk : win;
        for (size_t i = 0; i < len; i++) cnt[buf[off + i]]++;
        total += len;
    }
    size_t top = 0;
    for (size_t x = 1; x < octets; x++)
        if (cnt[x] > cnt[top]) top = x;
    if ((cnt[top] << (1 + 1 + 1 + 1 + 1)) < total) return 0; /* flat/random stream */
    for (size_t s = 0; s < n_chunks; s++) {
        size_t off = n_chunks == 1 ? 0 : (s * (bulk - win)) / (n_chunks - 1);
        size_t len = n_chunks == 1 ? bulk : win;
        const unsigned char *ch = buf + off;
        for (size_t i = 0; i + 1 < len; i++) {
            if (ch[i] == top && ch[i + 1] != top) after_top[ch[i + 1]]++, tot_at++;
            if (ch[i + 1] == top && ch[i] != top) before_top[ch[i]]++, tot_bt++;
        }
    }
    if (!tot_at || !tot_bt) return 0;
    size_t *after_x = nought(octets * octets, sizeof *after_x);
    size_t *before_x = nought(octets * octets, sizeof *before_x);
    for (size_t s = 0; s < n_chunks; s++) {
        size_t off = n_chunks == 1 ? 0 : (s * (bulk - win)) / (n_chunks - 1);
        size_t len = n_chunks == 1 ? bulk : win;
        const unsigned char *ch = buf + off;
        size_t i = 0;
        while (i < len) {
            size_t x = ch[i], j = i + 1;
            while (j < len && ch[j] == x) j++;
            size_t rlen = j - i;
            runs[x]++;
            if (rlen == (1 + 1)) dbl[x]++;
            if (rlen >= (1 + 1)) pair_x_x[x] += rlen - 1;
            if (i && ch[i - 1] == top) pair_top_x[x]++;
            if (j < len && ch[j] == top) pair_x_top[x]++;
            if (i && ch[i - 1] != top && ch[i - 1] != x)
                before_x[x * octets + ch[i - 1]]++, tot_bx[x]++;
            size_t k = j;
            while (k < len && ch[k] == top) k++;
            if (k < len && ch[k] != x)
                after_x[x * octets + ch[k]]++, tot_ax[x]++;
            i = j;
        }
    }
    size_t lo = total >> (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1); /* total / 512 */
    size_t hi = total >> (1 + 1 + 1 + 1);                     /* total / 16 */
    size_t min_dbl = (size_t)1 << (1 + 1);                    /* 4 */
    size_t min_rd = ((size_t)1 << (1 + 1 + 1 + 1)) + ((size_t)1 << (1 + 1 + 1)); /* 24 */
    size_t best_dbl_sym = 0, best_dbl = 0;
    size_t best_div_sym = 0, best_div = 0;
    for (size_t x = 1; x < octets; x++) {
        if (x == top || runs[x] < lo || runs[x] > hi || !tot_ax[x] || !tot_bx[x]) continue;
        if (cnt[x] > (runs[x] << 1)) continue;
        if ((pair_top_x[x] << (1 + 1 + 1 + 1 + 1)) >= runs[x]) continue;
        unsigned __int128 ovr_num = 0, ovl_num = 0;
        size_t rd = 0, in_r = 0;
        const size_t *ax_row = after_x + x * octets;
        const size_t *bx_row = before_x + x * octets;
        for (size_t y = 0; y < octets; y++) {
            size_t ax = ax_row[y];
            if (ax) {
                rd++;
                if (after_top[y]) in_r += ax;
                unsigned __int128 a = (unsigned __int128)ax * tot_at;
                unsigned __int128 b = (unsigned __int128)after_top[y] * tot_ax[x];
                ovr_num += a < b ? a : b;
            }
            size_t bx = bx_row[y];
            if (bx) {
                unsigned __int128 a = (unsigned __int128)bx * tot_bt;
                unsigned __int128 b = (unsigned __int128)before_top[y] * tot_bx[x];
                ovl_num += a < b ? a : b;
            }
        }
        unsigned __int128 ovr_den = (unsigned __int128)tot_ax[x] * tot_at;
        unsigned __int128 ovl_den = (unsigned __int128)tot_bx[x] * tot_bt;
        if ((in_r << (1 + 1)) < tot_ax[x] * (1 + 1 + 1)) continue;
        bool sym_ok = ((ovr_num << (1 + 1 + 1 + 1)) >= ovr_den && (ovl_num << (1 + 1 + 1)) >= ovl_den) ||
                      ((ovr_num << (1 + 1 + 1)) >= ovr_den * (1 + 1 + 1));
        if (!sym_ok) continue;
        if (dbl[x] >= min_dbl && (dbl[x] << (1 + 1 + 1 + 1 + 1)) >= runs[x] &&
            (unsigned __int128)pair_x_x[x] * total >= ((unsigned __int128)cnt[x] * cnt[x] << 1)) {
            if (dbl[x] > best_dbl) best_dbl = dbl[x], best_dbl_sym = x;
        }
        if (rd >= min_rd && (pair_x_top[x] << (1 + 1)) < runs[x] &&
            (ovr_num << 1) >= ovr_den && (ovl_num << (1 + 1)) >= ovl_den) {
            if (rd > best_div) best_div = rd, best_div_sym = x;
        }
    }
    free(after_x), free(before_x);
    return best_dbl_sym ? best_dbl_sym : best_div_sym;
}

/* Discover natural unbroken episode boundaries (double-delimiter breaks first, single-delimiter breaks second,
 * unbroken span fallback only on delimiter-free streams) and sort into warp-length cohorts. */
FiberEpisodeSpan *fiber_pool_index(const unsigned char *buf, size_t bulk, size_t line_sym,
                                   size_t target_len, size_t warp_size, size_t *n_out) {
    *n_out = 0;
    if (!bulk) return NULL;
    if (!line_sym) line_sym = discover_line_sym(buf, bulk);
    if (!target_len) target_len = (size_t)1 << (kib_shift() + (1 + 1)); /* 4 KiB minimum fallback */
    size_t min_len = target_len >> 1;
    if (!min_len) min_len = 1;
    size_t max_len = target_len + (target_len >> 1);
    if (max_len < target_len) max_len = target_len;
    size_t n = 0, cap = 0;
    FiberEpisodeSpan *eps = NULL;
    size_t pos = 0;
    while (pos < bulk) {
        size_t rem = bulk - pos;
        size_t end = bulk;
        if (rem > min_len) {
            size_t lim = rem < max_len ? bulk : pos + max_len;
            size_t soft = rem < target_len ? bulk : pos + target_len;
            size_t best_para = 0, best_line = 0;
            if (line_sym) {
                for (size_t i = pos + min_len; i < lim; i++) {
                    if (buf[i] == line_sym) {
                        if (i + 1 < bulk && buf[i + 1] == line_sym) {
                            best_para = i + 1 + 1;
                            if (i >= soft) break;
                        } else if (!best_line || i <= soft) {
                            best_line = i + 1;
                        }
                    }
                }
            }
            if (best_para) end = best_para;
            else if (best_line) end = best_line;
            else if (rem > max_len) end = pos + target_len;
        }
        if (end <= pos) end = bulk;
        size_t len = end - pos;
        eps = room_for(eps, &cap, n + 1, sizeof *eps);
        eps[n++] = (FiberEpisodeSpan){.start = pos, .len = len, .bucket = hold_places(len)};
        pos = end;
    }
    if (n > 1) {
        FiberEpisodeSpan *tmp = nought(n, sizeof *tmp);
        ep_sort(eps, tmp, n);
        free(tmp);
    }
    (void)warp_size;
    *n_out = n;
    return eps;
}

/* Unified cross-organ Solve-et-Coagula compaction under one global budget envelope:
 * compacts Holarchy L0/L1, CausalFaces, Steps, and Membrane.seq coherently. */
bool athena_economy_step(Athena *a) {
    Holarchy *h = &a->h;
    bool compacted = false;
    if (a->budget && h->lv[0].m.n_v > a->budget) {
        holarchy_compact(h, a->budget - (a->budget >> 1 >> 1));
        compacted = true;
    } else if (a->budget && h->n > 1) {
        size_t max_hi = 0;
        for (size_t k = 1; k < h->n; k++)
            if (h->lv[k].m.n_v > max_hi) max_hi = h->lv[k].m.n_v;
        if (max_hi > a->budget) {
            size_t keep0 = (size_t)((unsigned __int128)h->lv[0].m.n_v * (a->budget - (a->budget >> 1 >> 1)) / max_hi);
            holarchy_compact(h, keep0 ? keep0 : 1);
            compacted = true;
        }
    }
    if (compacted) steps_compact(&a->st), resonance_invalidate(&a->h.res);
    if (a->budget && a->membrane.chart.levels) {
        size_t mem_v_cap = a->budget >> (1 + 1 + 1 + 1); /* 1/16 of bottom vertex budget for Membrane.seq */
        if (mem_v_cap < ((size_t)1 << (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)))
            mem_v_cap = (size_t)1 << (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1);
        membrane_compact(&a->membrane, mem_v_cap);
    }
    if (!a->made.bare && holarchy_maybe_grow(h, a->budget)) {
        a->made.levels = h->n;
        if (a->rings.entry) a->rings.boundary = &h->lv[0].m;
    }
    if ((a->reg.settled || a->reg.any) && a->reg.rest && a->reg.kinds) {
        size_t K = a->reg.kinds;
        bool any_rest = false;
        for (size_t b = 0; b < K && !any_rest; b++) any_rest = a->reg.rest[b];
        if (any_rest) {
            if (a->st.rest_sym == NONE && a->reg.pair) {
                size_t best_r = NONE, best_f = 0;
                for (size_t b = 0; b < K; b++) {
                    if (!a->reg.rest[b]) continue;
                    size_t f = 0;
                    for (size_t x = 0; x < K; x++) f += a->reg.pair[b * K + x] != 0;
                    if (best_r == NONE || f > best_f) best_r = b, best_f = f;
                }
                if (best_r != NONE) a->st.rest_sym = best_r;
            }
            bool stack_m[(size_t)1 << CHAR_BIT], *mask = K <= ((size_t)1 << CHAR_BIT) ? stack_m : nought(K, sizeof *mask);
            for (size_t b = 0; b < K; b++) mask[b] = a->reg.rest[b];
            if (a->st.rest_sym < K) mask[a->st.rest_sym] = true;
            if (a->line && a->line < K) mask[a->line] = true;
            steps_filter_rests(&a->st, mask, K);
            if (mask != stack_m) free(mask);
        }
    }
    return compacted;
}

typedef struct {
    const Athena *a;
    Knower sees;
    Rings *rings;
    const unsigned char *buf;
    size_t n, ms;
    const atomic_bool *cancel;
} StreamSeen;

static size_t s_now_ms(const Athena *a) { return a->clock ? a->clock() : 0; }

static void stream_rings_in_order(void *ctx) {
    StreamSeen *s = ctx;
    size_t t0 = s_now_ms(s->a);
    for (size_t i = 0; i < s->n && !atomic_load_explicit(s->cancel, memory_order_relaxed); i++)
        s->sees.hear(s->sees.self, s->buf[i]);
    s->rings->unsaid = false, rings_settle(s->rings), s->ms = s_now_ms(s->a) - t0;
}

static void s_inert_hears(void *self, size_t sym) { (void)self, (void)sym; }
static void s_inert_rests(void *self) { (void)self; }
static bool s_inert_says(void *self, size_t *tilt, size_t n_sym, size_t *state) {
    return (void)self, (void)tilt, (void)n_sym, (void)state, false;
}

typedef struct {
    Counters *cs;
    const unsigned char *buf;
    size_t n;
    const atomic_bool *cancel;
} StreamCounted;

static void stream_counters_heard(void *ctx) {
    const StreamCounted *c = ctx;
    for (size_t i = 0; i < c->n && !atomic_load_explicit(c->cancel, memory_order_relaxed); i++)
        counters_hear(c->cs, c->buf[i]);
    atomic_store_explicit(&c->cs->beside, false, memory_order_release);
}

static size_t card_wait_ms(const Card *c) {
    if (!c) return 0;
    size_t launches = 0, ns = 0;
    size_t sec = card_waited(c, &launches, &ns);
    size_t k = dec_ten();
    size_t k3 = k * k * k;
    return sec * k3 + ns / (k3 * k3);
}

static size_t isqrt_u128(unsigned __int128 x) {
    unsigned __int128 r = 0, bit = (unsigned __int128)1 << ((SPAN_PLACES << 1) - (1 + 1));
    while (bit > x) bit >>= (1 + 1);
    while (bit) {
        if (x >= r + bit) x -= r + bit, r = (r >> 1) + bit;
        else r >>= 1;
        bit >>= (1 + 1);
    }
    return (size_t)r;
}

bool contour_carrier_step(ContourCarrier *c, size_t sym, bool laminar, size_t *absence_surprise_out) {
    if (absence_surprise_out) *absence_surprise_out = 0;
    if (!c) return false;
    size_t lock_min = c->period ? (1 + 1 + 1) : (1 + 1);
    if (laminar && sym == c->expected_sym && (c->run_len || c->anchor_sym == sym || c->period)) {
        c->run_len++;
        if (c->period == (1 + 1)) {
            size_t tmp = c->anchor_sym;
            c->anchor_sym = c->expected_sym, c->expected_sym = tmp;
        }
        if (c->run_len >= lock_min) {
            c->carrier_hits++;
            return true;
        }
        return false;
    }
    if (laminar && !c->run_len && !c->period && c->anchor_sym != NONE && sym != c->expected_sym) {
        /* Candidate period-2 alternating contour (e.g. a,b,a,b): requires >=3 matches to lock. */
        size_t prev = c->expected_sym;
        c->anchor_sym = sym, c->expected_sym = prev, c->period = 1 + 1, c->run_len = 1;
        return false;
    }
    if (c->run_len >= lock_min) {
        if (c->transitions && c->run_len + c->var_mad < c->mean_run && absence_surprise_out)
            *absence_surprise_out = hold_places(c->mean_run - c->run_len);
        size_t diff = c->run_len > c->mean_run ? c->run_len - c->mean_run : c->mean_run - c->run_len;
        size_t sh = hold_places(c->transitions + 1);
        if (!c->transitions) c->mean_run = c->run_len, c->var_mad = 0;
        else {
            if (c->run_len > c->mean_run) c->mean_run += diff >> sh;
            else c->mean_run -= diff >> sh;
            if (diff > c->var_mad) c->var_mad += (diff - c->var_mad) >> sh;
            else c->var_mad -= (c->var_mad - diff) >> sh;
        }
        c->transitions++;
    }
    c->run_len = 0, c->period = 0, c->anchor_sym = sym, c->expected_sym = sym;
    return false;
}

void athena_sqrt_allocation(const size_t *I, size_t n, size_t B, size_t *r_out,
                            size_t *adapt_cost_q16, size_t *lockstep_cost_q16) {
    if (adapt_cost_q16) *adapt_cost_q16 = 0;
    if (lockstep_cost_q16) *lockstep_cost_q16 = 0;
    if (!I || !n || !B || !r_out) return;
    size_t *s = nought(n, sizeof *s);
    unsigned __int128 Z = 0, sum_I = 0;
    for (size_t i = 0; i < n; i++) {
        size_t iv = I[i] ? I[i] : 1;
        sum_I += iv;
        s[i] = isqrt_u128((unsigned __int128)iv << HOLD_FRACTION);
        if (!s[i]) s[i] = 1;
        Z += s[i];
    }
    size_t used = 0;
    for (size_t i = 0; i < n; i++) {
        size_t r = (size_t)(((unsigned __int128)B * s[i]) / Z);
        if (!r && B >= n) r = 1;
        r_out[i] = r, used += r;
    }
    while (used < B) {
        size_t best = 0;
        unsigned __int128 best_num = 0;
        for (size_t i = 0; i < n; i++) {
            unsigned __int128 num = (unsigned __int128)B * s[i];
            unsigned __int128 have = (unsigned __int128)r_out[i] * Z;
            unsigned __int128 rem = num > have ? num - have : 0;
            if (rem > best_num) best_num = rem, best = i;
        }
        r_out[best]++, used++;
    }
    while (used > B) {
        size_t worst = 0;
        size_t worst_r = 0;
        for (size_t i = 0; i < n; i++)
            if (r_out[i] > 1 && r_out[i] > worst_r) worst_r = r_out[i], worst = i;
        if (worst_r <= 1) break;
        r_out[worst]--, used--;
    }
    unsigned __int128 ja = 0, jl = 0;
    for (size_t i = 0; i < n; i++) {
        size_t iv = I[i] ? I[i] : 1, ri = r_out[i] ? r_out[i] : 1;
        ja += ((unsigned __int128)iv << HOLD_FRACTION) / ri;
        jl += (((unsigned __int128)iv * n) << HOLD_FRACTION) / B;
    }
    (void)sum_I;
    if (adapt_cost_q16) *adapt_cost_q16 = (size_t)ja;
    if (lockstep_cost_q16) *lockstep_cost_q16 = (size_t)jl;
    free(s);
}

void athena_unlay(Athena *a) {
    if (!a) return;
    if (a->h.n && a->h.lv[0].m.laid.card) holarchy_lay(&a->h, NULL);
    if (a->membrane.chart.levels) membrane_attach_card(&a->membrane, NULL);
}

/* Continuous elastic FiberPool ingestion:
 * - Never slices episodes mid-record or forces global holarchy_partition mid-stream.
 * - Retires ONLY finished lanes via GPU simplex_moment_retire + host per-lane retirement.
 * - Runs per-place ContourCarrier (noise plasticity suppression + ABSENCE_BREAK inflection),
 *   inflection-weighted leaf_bin, persistent VRAM (stay_laid), and L21 adaptive susceptibility telemetry. */
void athena_hear_stream(Athena *a, const unsigned char *buf, size_t bulk, FiberPoolStats *stats_out) {
    Holarchy *h = &a->h;
    Rings *rings = &a->rings;
    size_t places = a->made.places ? a->made.places : 1;
    bool sight = a->made.sight, bare = a->made.bare;
    if (stats_out) memset(stats_out, 0, sizeof *stats_out);

    if (a->budget) {
        size_t share = a->budget / places >> 1 >> 1 >> 1;
        size_t deep_b = hold_places(a->budget);
        size_t cap_l = hold_product(deep_b, deep_b, "lend cap");
        h->lend_most = share < cap_l ? share : cap_l;
        h->hold.window = h->stretch_most = h->lend_most << 1 << 1;
        h->hold.whole = h->here;
    }

    size_t deep = hold_places(hold_sum(a->st.heard, bulk, "what she has heard"));
    size_t min_ep = hold_product(deep, deep, "a share");
    size_t used = min_ep ? bulk / min_ep : places;
    used = used < places ? (used ? used : 1) : places;

    /* Cleanly separate from any prior sitting before streaming fresh episodes. */
    if (bulk && !bare && a->st.calibrated && a->st.heard && (used > 1 || a->st.n_place > 1) && !a->load_from) {
        steps_separate(&a->st);
        holarchy_partition(h, places);
    }

    /* Target natural episode span: ~2 unbroken episodes per lane so Graham LPT packing
     * eliminates straggler tails and exercises continuous per-lane retirement. */
    size_t target_len = used ? bulk / (used << 1) : bulk;
    if (target_len < min_ep) target_len = min_ep;
    if (!a->line) a->line = discover_line_sym(buf, bulk);
    if (a->line) a->st.rest_sym = a->line;
    size_t warp = (size_t)1 << (1 + 1 + 1 + 1 + 1);
    size_t n_eps = 0;
    FiberEpisodeSpan *eps = fiber_pool_index(buf, bulk, a->line, target_len, warp, &n_eps);
    if (!n_eps) {
        a->bulk = bulk, a->moments = 0, a->spent = a->counted = 0;
        return;
    }

    atomic_bool cancel = false;
    StreamCounted heard = {&a->cs, buf, bare ? 0 : bulk, &cancel};
    a->cs.as_of = true, atomic_store(&a->cs.beside, true);
    Aside *counting = aside_begin(a->crew, stream_counters_heard, &heard);
    size_t t0 = s_now_ms(a);

    rings->unsaid = true;
    if (a->eye && rings->entry && !rings->deferred) rings_defer(rings);
    StreamSeen seen = {a, a->sees, rings, buf, sight ? bulk : 0, 0, &cancel};
    Knower *was = malloc((h->n_knowers + 1) * sizeof *was);
    if (h->n_knowers) memcpy(was, h->knower, h->n_knowers * sizeof *was);
    for (size_t j = 0; j < h->n_knowers; j++)
        if ((a->eye && (h->knower[j].self == rings || h->knower[j].self == a)) || (!bare && bulk && h->knower[j].self == &a->cs))
            h->knower[j] = (Knower){NULL, s_inert_hears, s_inert_hears, s_inert_rests, s_inert_says,
                                    h->knower[j].beside, h->knower[j].hers,
                                    NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL};
    if (a->card && a->membrane.chart.levels && !a->membrane.card) membrane_attach_card(&a->membrane, a->card);
    athena_mem_snap_begin(a);
    Aside *seeing = a->eye ? aside_begin(a->crew, stream_rings_in_order, &seen) : NULL;
    if (!a->eye) stream_rings_in_order(&seen);
    size_t t1 = s_now_ms(a);

    size_t active_cap = used < n_eps ? used : n_eps;
    size_t *lane_start = nought(places, sizeof *lane_start);
    size_t *lane_pos = nought(places, sizeof *lane_pos);
    size_t *lane_end = nought(places, sizeof *lane_end);
    bool *lane_live = nought(places, sizeof *lane_live);
    size_t *place = nought(places, sizeof *place);
    size_t *sym = nought(places, sizeof *sym);
    size_t *retire = nought(places, sizeof *retire);

    size_t next_ep = 0, live_count = 0;
    for (size_t k = 0; k < active_cap && next_ep < n_eps; k++) {
        lane_start[k] = eps[next_ep].start;
        lane_pos[k] = eps[next_ep].start;
        lane_end[k] = eps[next_ep].start + eps[next_ep].len;
        lane_live[k] = true;
        next_ep++, live_count++;
    }
    size_t peak_active = live_count, retired_total = 0;
    size_t est_moments = active_cap ? (bulk + active_cap - 1) / active_cap : 1;
    if (!est_moments) est_moments = 1;

    size_t t_lay0 = s_now_ms(a);
    if (a->card && !h->lv[0].m.laid.card) holarchy_lay(h, a->card);
    size_t lay_ms = s_now_ms(a) - t_lay0;
    size_t t_stream0 = s_now_ms(a);
    size_t gpu0_ms = card_wait_ms(a->card);
    size_t spent = 0, counted = 0, W = hold_lg((size_t)1 << (SPAN_PLACES >> 1));
    memset(&a->hear_mob, 0, sizeof a->hear_mob);

    for (size_t lv = 0; lv < h->n; lv++) h->lv[lv].m.inflect_bin = true;
    ContourCarrier *carriers = nought(places, sizeof *carriers);
    for (size_t k = 0; k < places; k++) carriers[k].anchor_sym = NONE, carriers[k].expected_sym = NONE;
    bool *skip_mask = nought(places, sizeof *skip_mask);
    size_t contour_skips = 0, absence_breaks = 0, n_I_mom = 0;
    size_t I_coh_cap = (size_t)1 << (1 + 1 + 1 + 1 + 1 + 1), I_coh_n = 0;
    size_t *I_coh = nought(I_coh_cap, sizeof *I_coh);
    size_t *r_alloc = nought(I_coh_cap, sizeof *r_alloc);
    size_t base_comp_stride = (size_t)1 << (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1);
    size_t comp_stride = base_comp_stride;
    size_t mean_r = (size_t)1 << (1 + 1);
    size_t target_active = active_cap;
    size_t active_min = (active_cap + 1) >> 1;
    if (!active_min) active_min = 1;
    size_t cur_ac_q16 = 0, cur_lc_q16 = 0, cur_slot = 0, prev_slot = NONE;

    size_t t = 0, bytes_done = 0;
    size_t progress_step = (est_moments >> (1 + 1 + 1 + 1)) + 1;
    while (live_count) {
        size_t m = 0;
        for (size_t k = 0; k < places; k++) {
            if (!lane_live[k]) continue;
            size_t b_sym = buf[lane_pos[k]++];
            const ContourCarrier *cc = &carriers[k];
            size_t lock_min = cc->period ? (1 + 1 + 1) : (1 + 1);
            skip_mask[m] = cc->run_len >= lock_min && b_sym == cc->expected_sym;
            place[m] = k;
            sym[m++] = b_sym;
        }
        if (!m) break;
        h->lv[0].m.lane_skip = skip_mask, h->lv[0].m.lane_skip_n = m;
        size_t was_ms = s_now_ms(a), was_heard = a->st.heard;
        holarchy_moment(h, m, place, sym);
        h->lv[0].m.lane_skip = NULL, h->lv[0].m.lane_skip_n = 0;
        bytes_done += m;

        size_t wave0 = h->lv[0].m.wave;
        size_t lam_thr = wave0 >> 1;
        size_t w_bits = (SPAN_PLACES >> 1) + 1;
        bool half_done = bytes_done >= (bulk >> 1);
        unsigned __int128 h_sum = 0, h_sq = 0;
        for (size_t i = 0; i < m; i++) {
            size_t k = place[i], fl = h->lv[0].out[i].flow;
            size_t abs_s = 0;
            bool locked = contour_carrier_step(&carriers[k], sym[i], fl >= lam_thr, &abs_s);
            if (locked) contour_skips++;
            if (abs_s) absence_breaks++;
            size_t hp = fl ? w_bits - hold_places(fl) : w_bits;
            h_sum += hp, h_sq += (unsigned __int128)hp * hp;
            if (half_done) {
                spent += fl ? W - hold_lg(fl) : W + ((size_t)1 << HOLD_FRACTION);
                counted++;
                size_t pos_k = lane_pos[k];
                size_t ph = (pos_k > lane_start[k] + 1) ? carto_sym_phase(h, buf[pos_k - (1 + 1)]) : CARTO_PHASE_REST;
                carto_hear_bulk(&a->hear_mob, fl, wave0, ph);
            }
        }
        if (m > 1) {
            unsigned __int128 eh2 = h_sq / m, eh = h_sum / m;
            unsigned __int128 var_t = eh2 > eh * eh ? eh2 - eh * eh : 0;
            if (!var_t) var_t = 1;
            size_t stride_m = (est_moments / I_coh_cap) + 1;
            size_t slot = (n_I_mom / stride_m) % I_coh_cap;
            if (slot + 1 > I_coh_n) I_coh_n = slot + 1;
            cur_slot = slot;
            n_I_mom++;
            size_t cap_v = SIZE_MAX >> (1 + 1 + 1 + 1);
            size_t add_v = (size_t)(var_t > cap_v ? cap_v : var_t);
            I_coh[slot] = (I_coh[slot] > cap_v - add_v) ? cap_v : I_coh[slot] + add_v;
        }

        /* Per-lane natural episode retirement & immediate re-binding without global take_back! */
        size_t n_ret = 0;
        for (size_t i = 0; i < m; i++) {
            size_t k = place[i];
            if (lane_pos[k] >= lane_end[k]) {
                lane_live[k] = false;
                live_count--;
                carriers[k] = (ContourCarrier){.anchor_sym = NONE, .expected_sym = NONE};
                retire[n_ret++] = k;
            }
        }
        if (I_coh_n > 1 && (cur_slot != prev_slot || !(t % comp_stride))) {
            prev_slot = cur_slot;
            /* Causal L21_ADAPTIVE_BANDWIDTH scheduling: sqrtAllocation modulates both
             * active lane concurrency (target_active) and economy/steps compaction stride. */
            athena_sqrt_allocation(I_coh, I_coh_n, hold_product(I_coh_n, mean_r, "stream sqrt B"),
                                   r_alloc, &cur_ac_q16, &cur_lc_q16);
            size_t cur_r = r_alloc[cur_slot] ? r_alloc[cur_slot] : 1;
            comp_stride = hold_product(base_comp_stride, mean_r, "comp stride") / cur_r;
            if (!comp_stride) comp_stride = 1;
            if (comp_stride > (base_comp_stride << 1)) comp_stride = base_comp_stride << 1;
            target_active = hold_product(active_cap, cur_r, "target active") / mean_r;
            if (target_active < active_min) target_active = active_min;
            if (target_active > active_cap) target_active = active_cap;
        }
        if (n_ret) {
            holarchy_retire_places(h, retire, n_ret, places, true);
            if (!bare) {
                for (size_t i = 0; i < n_ret; i++) steps_retire_place(&a->st, retire[i]);
            }
            retired_total += n_ret;
            for (size_t i = 0; i < n_ret && next_ep < n_eps && (live_count < target_active || !live_count); i++) {
                size_t k = retire[i];
                lane_start[k] = eps[next_ep].start;
                lane_pos[k] = eps[next_ep].start;
                lane_end[k] = eps[next_ep].start + eps[next_ep].len;
                lane_live[k] = true;
                next_ep++, live_count++;
            }
            if (live_count > peak_active) peak_active = live_count;
        }
        /* Wake previously throttled idle lanes when cohort susceptibility raises target_active. */
        for (size_t k = 0; k < active_cap && live_count < target_active && next_ep < n_eps; k++) {
            if (lane_live[k]) continue;
            lane_start[k] = eps[next_ep].start;
            lane_pos[k] = eps[next_ep].start;
            lane_end[k] = eps[next_ep].start + eps[next_ep].len;
            lane_live[k] = true;
            next_ep++, live_count++;
            if (live_count > peak_active) peak_active = live_count;
        }

        bool compacted = athena_economy_step(a);
        if (!bare && !compacted && a->budget && !(t % comp_stride))
            steps_compact(&a->st);

        if (a->stop && atomic_load(a->stop) && t > 0 && bytes_done < bulk) {
            size_t elapsed = s_now_ms(a) - t1;
            size_t rem_ms = bytes_done ? (size_t)((unsigned __int128)elapsed * (bulk - bytes_done) / bytes_done) : 0;
            if (rem_ms > a->stop_within) {
                a->dropped = true, atomic_store(&cancel, true);
                break;
            }
        }

        t++;
        if (t % progress_step == 0 && a->progress) a->progress(a, t, est_moments);
        size_t rss_mask = ((size_t)1 << (1 + 1 + 1 + 1 + 1 + 1)) - 1;
        size_t held = a->held_most && a->log && (compacted || !(t & rss_mask)) ? a->held_most() : 0;
        if (held > a->held_told + (a->held_told >> 1 >> 1 >> 1)) {
            fprintf(a->log,
                    "athena: moment %zu raised the cores' memory at most to %zu MB in %zu ms (vertices %zu and %zu%s; the steps heard %zu to %zu)\n",
                    t, held, s_now_ms(a) - was_ms, h->lv[0].m.n_v, h->n > 1 ? h->lv[1].m.n_v : 0,
                    compacted ? ", compacted" : "", was_heard, a->st.heard);
            a->held_told = held;
        }
    }

    size_t gpu1_ms = card_wait_ms(a->card);
    if (!a->dropped) holarchy_heard(h);
    a->places_ms = s_now_ms(a) - t_stream0, a->spent = spent, a->counted = counted, a->bulk = bulk, a->moments = t;
    if (a->card && !a->dropped && !a->stay_laid && !(bare && a->budget)) athena_unlay(a);

    free(carriers), free(skip_mask);
    free(eps), free(lane_start), free(lane_pos), free(lane_end), free(lane_live), free(place), free(sym), free(retire);

    aside_end(seeing);
    athena_mem_snap_end(a);
    if (rings->deferred && !a->dropped && !rings->card_only) rings_restore(rings);
    if (h->n_knowers) memcpy(h->knower, was, h->n_knowers * sizeof *was);
    free(was);
    a->rings_ms = seen.ms, a->order_ms = t1 - t0, a->counters_ms = s_now_ms(a);
    aside_end(counting), a->counters_ms = s_now_ms(a) - a->counters_ms;

    if (stats_out) {
        stats_out->episodes = n_eps;
        stats_out->retired_lanes = retired_total;
        stats_out->peak_active = peak_active;
        stats_out->final_active = active_cap;
        stats_out->gpu_ms = gpu1_ms >= gpu0_ms ? gpu1_ms - gpu0_ms : 0;
        stats_out->host_ms = a->places_ms >= stats_out->gpu_ms ? a->places_ms - stats_out->gpu_ms : 0;
        stats_out->lay_ms = lay_ms;
        stats_out->contour_skips = contour_skips;
        stats_out->absence_breaks = absence_breaks;
        size_t save_pm = 0;
        if (I_coh_n > 1) {
            if (!cur_lc_q16)
                athena_sqrt_allocation(I_coh, I_coh_n, hold_product(I_coh_n, mean_r, "stream sqrt B"),
                                       r_alloc, &cur_ac_q16, &cur_lc_q16);
            size_t mil = dec_ten() * dec_ten() * dec_ten();
            if (cur_lc_q16 > cur_ac_q16 && cur_lc_q16)
                save_pm = (size_t)(((unsigned __int128)(cur_lc_q16 - cur_ac_q16) * mil) / cur_lc_q16);
        }
        stats_out->adaptive_save_pm = save_pm;
    }
    free(r_alloc);
    free(I_coh);
}

/* ---- Stage 22.B: Exact Integer Friction-Plasticity Active Episode Ecology ------------------------------------------------ */

static size_t gcd_sz(size_t a, size_t b) {
    while (b) {
        size_t t = a % b;
        a = b, b = t;
    }
    return a;
}

size_t fiber_fib_coprime(size_t n) {
    if (n <= 1 + 1) return 1;
    size_t a = 1, b = 1;
    while (a + b < n) {
        size_t c = a + b;
        a = b, b = c;
    }
    /* Prefer the Fibonacci predecessor closest to n / phi that is strictly coprime to n. */
    size_t target = a;
    if (target < 1) target = 1;
    if (gcd_sz(target, n) == 1) return target;
    for (size_t d = 1; d < n; d++) {
        if (target + d < n && gcd_sz(target + d, n) == 1) return target + d;
        if (target > d && gcd_sz(target - d, n) == 1) return target - d;
    }
    return 1;
}

static bool ep_earlier(FiberEpisodeSpan a, FiberEpisodeSpan b) {
    return a.start < b.start;
}

static void ep_sort_start(FiberEpisodeSpan *a, FiberEpisodeSpan *tmp, size_t n) {
    if (n <= 1) return;
    size_t mid = n >> 1;
    ep_sort_start(a, tmp, mid);
    ep_sort_start(a + mid, tmp + mid, n - mid);
    size_t i = 0, j = mid, k = 0;
    while (i < mid && j < n) tmp[k++] = ep_earlier(a[i], a[j]) ? a[i++] : a[j++];
    while (i < mid) tmp[k++] = a[i++];
    while (j < n) tmp[k++] = a[j++];
    memcpy(a, tmp, n * sizeof *a);
}

void athena_hear_ecology(Athena *a, const unsigned char *buf, size_t bulk,
                         size_t rounds, size_t target_len, bool keep_visits, FiberEcologyStats *stats_out) {
    if (stats_out) memset(stats_out, 0, sizeof *stats_out);
    if (!a || !buf || !bulk || !rounds) return;
    Holarchy *h = &a->h;
    size_t places = a->made.places ? a->made.places : 1;
    bool bare = a->made.bare;
    if (!a->line) a->line = discover_line_sym(buf, bulk);
    if (a->line) a->st.rest_sym = a->line;
    size_t warp = (size_t)1 << (1 + 1 + 1 + 1 + 1);
    size_t n_eps = 0;
    FiberEpisodeSpan *eps = fiber_pool_index(buf, bulk, a->line, target_len, warp, &n_eps);
    if (!n_eps) return;
    if (n_eps > 1) {
        FiberEpisodeSpan *tmp = nought(n_eps, sizeof *tmp);
        ep_sort_start(eps, tmp, n_eps);
        free(tmp);
    }

    size_t one = (size_t)1 << HOLD_FRACTION;
    size_t W = hold_lg((size_t)1 << (SPAN_PLACES >> 1));
    size_t stride = fiber_fib_coprime(n_eps);

    size_t *ep_prev = nought(n_eps, sizeof *ep_prev);
    size_t *ep_purity = nought(n_eps, sizeof *ep_purity);
    size_t *ep_I = nought(n_eps, sizeof *ep_I);
    size_t *ep_bonus = nought(n_eps, sizeof *ep_bonus);
    size_t *ep_weight = nought(n_eps, sizeof *ep_weight);
    size_t *ep_credit = nought(n_eps, sizeof *ep_credit);
    size_t *ep_visits = nought(n_eps, sizeof *ep_visits);
    size_t *sched = nought(n_eps, sizeof *sched);
    for (size_t e = 0; e < n_eps; e++) ep_weight[e] = one, ep_I[e] = one;

    size_t *lane_ep = nought(places, sizeof *lane_ep);
    size_t *lane_pos = nought(places, sizeof *lane_pos);
    size_t *lane_end = nought(places, sizeof *lane_end);
    size_t *lane_bits = nought(places, sizeof *lane_bits);
    unsigned __int128 *lane_bits_sq = nought(places, sizeof *lane_bits_sq);
    size_t *lane_str = nought(places, sizeof *lane_str);
    size_t *lane_fork = nought(places, sizeof *lane_fork);
    bool *lane_live = nought(places, sizeof *lane_live);
    size_t *place = nought(places, sizeof *place);
    size_t *sym = nought(places, sizeof *sym);
    size_t *retire = nought(places, sizeof *retire);

    bool laid_here = false;
    if (a->card && !h->lv[0].m.laid.card) holarchy_lay(h, a->card), laid_here = true;

    size_t total_visits = 0, total_gain = 0, bytes_heard = 0, adapt_J = 0, lock_J = 0;
    for (size_t rd = 0; rd < rounds; rd++) {
        /* Round 0: deterministic golden-stride full coverage; Round >= 1: exact L21_ADAPTIVE_BANDWIDTH
         * sqrtAllocation (AdaptiveBandwidthCascade.lean) combined with non-noise structural purity floor
         * and Bresenham/sigma-delta herding. */
        if (!rd) {
            for (size_t s = 0; s < n_eps; s++) sched[s] = (s * stride) % n_eps;
        } else {
            size_t *r_alloc = nought(n_eps, sizeof *r_alloc);
            athena_sqrt_allocation(ep_I, n_eps, hold_product(n_eps, one, "sqrt alloc"), r_alloc, &adapt_J, &lock_J);
            size_t w_sum = 0;
            for (size_t e = 0; e < n_eps; e++) {
                ep_weight[e] = r_alloc[e] + ep_bonus[e];
                w_sum += ep_weight[e];
            }
            free(r_alloc);
            if (!w_sum) w_sum = 1;
            for (size_t s = 0; s < n_eps; s++) {
                size_t best_e = 0, best_c = 0;
                for (size_t t = 0; t < n_eps; t++) {
                    size_t e = ((s + t) * stride) % n_eps;
                    ep_credit[e] += ep_weight[e];
                    if (!t || ep_credit[e] > best_c) best_c = ep_credit[e], best_e = e;
                }
                if (ep_credit[best_e] >= w_sum) ep_credit[best_e] -= w_sum;
                else ep_credit[best_e] = 0;
                sched[s] = best_e;
            }
        }

        size_t active_cap = places < n_eps ? places : n_eps;
        size_t next_s = 0, live_count = 0;
        for (size_t k = 0; k < active_cap && next_s < n_eps; k++) {
            size_t e = sched[next_s++];
            lane_ep[k] = e;
            lane_pos[k] = eps[e].start;
            lane_end[k] = eps[e].start + eps[e].len;
            lane_bits[k] = 0, lane_bits_sq[k] = 0, lane_str[k] = 0, lane_fork[k] = 0;
            lane_live[k] = true;
            live_count++;
        }

        while (live_count) {
            size_t m = 0;
            for (size_t k = 0; k < places; k++) {
                if (!lane_live[k]) continue;
                place[m] = k;
                sym[m++] = buf[lane_pos[k]++];
            }
            if (!m) break;
            holarchy_moment(h, m, place, sym);
            bytes_heard += m;

            size_t wave0 = h->lv[0].m.wave;
            size_t lam_thr = wave0 >> 1;
            size_t fork_thr = wave0 >> (1 + 1 + 1 + 1);
            size_t n_ret = 0;
            for (size_t i = 0; i < m; i++) {
                size_t k = place[i], fl = h->lv[0].out[i].flow;
                size_t b = fl ? W - hold_lg(fl) : W + one;
                size_t bs = b >> (HOLD_FRACTION >> 1);
                lane_bits[k] += b;
                lane_bits_sq[k] += (unsigned __int128)bs * bs;
                if (fl <= fork_thr) lane_fork[k]++;
                else if (fl <= lam_thr) lane_str[k]++;
                if (lane_pos[k] >= lane_end[k]) {
                    size_t e = lane_ep[k], elen = eps[e].len ? eps[e].len : 1;
                    size_t mean_q16 = lane_bits[k] / elen;
                    size_t mean_q8 = mean_q16 >> (HOLD_FRACTION >> 1);
                    unsigned __int128 eh2 = lane_bits_sq[k] / elen;
                    size_t var_q16 = eh2 > (unsigned __int128)mean_q8 * mean_q8 ? (size_t)(eh2 - (unsigned __int128)mean_q8 * mean_q8) : 1;
                    size_t str_q16 = (size_t)(((unsigned __int128)lane_str[k] << HOLD_FRACTION) / elen);
                    /* Structural susceptibility purity p = str / (str + fork + 1):
                     * ~0.04 on flat high-entropy noise (>=4b fork-dominated) vs ~0.85 on structured grammar/code. */
                    size_t nonlam = lane_str[k] + lane_fork[k] + 1;
                    size_t pur_q16 = (size_t)(((unsigned __int128)lane_str[k] << HOLD_FRACTION) / nonlam);
                    size_t eff_pur = !ep_visits[e] ? pur_q16 : (pur_q16 < ep_purity[e] ? pur_q16 : ep_purity[e]);
                    if (!ep_visits[e]) {
                        ep_prev[e] = mean_q16;
                        ep_purity[e] = pur_q16;
                        size_t sig = (size_t)(((unsigned __int128)str_q16 * pur_q16) >> HOLD_FRACTION);
                        ep_bonus[e] = sig << (1 + 1);
                    } else {
                        size_t gain = ep_prev[e] > mean_q16 ? ep_prev[e] - mean_q16 : 0;
                        ep_prev[e] = mean_q16;
                        total_gain += gain;
                        size_t sig = (size_t)(((unsigned __int128)str_q16 * eff_pur) >> HOLD_FRACTION);
                        size_t g_term = (size_t)(((unsigned __int128)gain * eff_pur) >> HOLD_FRACTION);
                        size_t boost = (size_t)(((unsigned __int128)sig * (one + (g_term << 1))) >> HOLD_FRACTION);
                        ep_bonus[e] = (ep_bonus[e] >> 1) + (boost << 1);
                    }
                    /* Local effective Fisher susceptibility I_e weighted by structural purity (zero noise hijack). */
                    size_t I_eff = (size_t)(((unsigned __int128)var_q16 * eff_pur) >> HOLD_FRACTION);
                    ep_I[e] = I_eff ? I_eff : 1;
                    ep_weight[e] = one + ep_bonus[e];
                    ep_visits[e]++;
                    total_visits++;
                    lane_live[k] = false;
                    live_count--;
                    retire[n_ret++] = k;
                }
            }
            if (n_ret) {
                holarchy_retire_places(h, retire, n_ret, places, true);
                if (!bare)
                    for (size_t i = 0; i < n_ret; i++) steps_retire_place(&a->st, retire[i]);
                for (size_t i = 0; i < n_ret && next_s < n_eps; i++) {
                    size_t k = retire[i], e = sched[next_s++];
                    lane_ep[k] = e;
                    lane_pos[k] = eps[e].start;
                    lane_end[k] = eps[e].start + eps[e].len;
                    lane_bits[k] = 0, lane_bits_sq[k] = 0, lane_str[k] = 0, lane_fork[k] = 0;
                    lane_live[k] = true;
                    live_count++;
                }
            }
            (void)athena_economy_step(a);
        }
    }

    holarchy_heard(h);
    if (laid_here && !a->stay_laid) holarchy_lay(h, NULL);

    if (stats_out) {
        size_t min_v = ep_visits[0], max_v = ep_visits[0];
        for (size_t e = 1; e < n_eps; e++) {
            if (ep_visits[e] < min_v) min_v = ep_visits[e];
            if (ep_visits[e] > max_v) max_v = ep_visits[e];
        }
        stats_out->episodes = n_eps;
        stats_out->rounds = rounds;
        stats_out->total_visits = total_visits;
        stats_out->min_visits = min_v;
        stats_out->max_visits = max_v;
        stats_out->total_gain_q16 = total_gain;
        stats_out->bytes_heard = bytes_heard;
        stats_out->adapt_cost_q16 = adapt_J;
        stats_out->lockstep_cost_q16 = lock_J;
        if (keep_visits) stats_out->visits = ep_visits, ep_visits = NULL;
    }

    free(eps), free(ep_prev), free(ep_purity), free(ep_I), free(ep_bonus), free(ep_weight), free(ep_credit), free(ep_visits), free(sched);
    free(lane_ep), free(lane_pos), free(lane_end), free(lane_bits), free(lane_bits_sq), free(lane_str), free(lane_fork), free(lane_live);
    free(place), free(sym), free(retire);
}

/* ---- Stage 22.C: Closed-Loop Live GPU-Resident Laid Field Play ----------------------------------------------------------- */

void athena_play_laid(Athena *a, const unsigned char *const *prompts, const size_t *prompt_lens,
                      size_t n_prompts, size_t max_reply, AthenaPlayJudge judge, const void *judge_ctx,
                      AthenaPlayStats *stats_out) {
    if (stats_out) memset(stats_out, 0, sizeof *stats_out);
    if (!a || !prompts || !prompt_lens || !n_prompts || !max_reply || !a->h.n) return;
    Simplex *m = &a->h.lv[0].m;
    bool laid_here = false;
    if (!m->laid.card) {
        Card *c = a->card ? a->card : card_here();
        simplex_lay(m, c);
        laid_here = true;
    }
    size_t places = a->made.places ? a->made.places : 1;

    Field f;
    field_init(&f, m->laid.card);
    field_attach_laid(&f, m);

    size_t *fidx = nought(n_prompts, sizeof *fidx);
    size_t *pos = nought(n_prompts, sizeof *pos);
    size_t *emitted = nought(n_prompts, sizeof *emitted);
    size_t *ep_idx = nought(n_prompts, sizeof *ep_idx);
    for (size_t i = 0; i < n_prompts; i++) {
        fidx[i] = field_fiber_add(&f, m, i + 1, i % places, FIBER_PROBE);
        ep_idx[i] = NONE;
    }

    size_t max_steps = 0;
    for (size_t i = 0; i < n_prompts; i++) {
        size_t need = prompt_lens[i] + max_reply;
        if (need > max_steps) max_steps = need;
    }

    for (size_t step = 0; step < max_steps; step++) {
        for (size_t i = 0; i < n_prompts; i++) {
            size_t idx = fidx[i];
            if (pos[i] < prompt_lens[i]) {
                field_fiber_set_mode(&f, idx, FIBER_PROBE, (size_t)prompts[i][pos[i]]);
            } else if (emitted[i] < max_reply) {
                field_fiber_set_mode(&f, idx, FIBER_PROPOSE, 0);
            } else {
                field_fiber_set_mode(&f, idx, FIBER_NAVIGATE, 0);
            }
        }
        field_step_laid(&f, m);
        for (size_t i = 0; i < n_prompts; i++) {
            if (pos[i] < prompt_lens[i]) {
                pos[i]++;
            } else if (emitted[i] < max_reply) {
                if (ep_idx[i] == NONE) ep_idx[i] = f.fibers[fidx[i]].active_episode;
                emitted[i]++;
            }
        }
    }

    unsigned char *reply_buf = nought(max_reply + 1, sizeof *reply_buf);
    bool *accepted = nought(n_prompts, sizeof *accepted);
    size_t n_acc = 0, n_rej = 0;
    /* External authority ID strictly disjoint from all fiber logical IDs (1..n_prompts). */
    size_t auth_id = n_prompts + 1 + 1;
    for (size_t i = 0; i < n_prompts; i++) {
        if (ep_idx[i] == NONE || ep_idx[i] >= f.n_episodes) continue;
        const FiberEpisode *ep = &f.episodes[ep_idx[i]];
        size_t rlen = ep->n_syms < max_reply ? ep->n_syms : max_reply;
        for (size_t j = 0; j < rlen; j++)
            reply_buf[j] = (unsigned char)(ep->syms[j] < ((size_t)1 << CHAR_BIT) ? ep->syms[j] : 0);
        reply_buf[rlen] = 0;
        bool ok = judge ? judge(judge_ctx, prompts[i], prompt_lens[i], reply_buf, rlen) : false;
        FiberVerdict v = ok ? VERDICT_ACCEPT : VERDICT_REJECT;
        SealStatus st = field_seal(&f, PROV_EXTERNAL, auth_id, ep->origin_id, ep->origin_gen, ep->episode_id, ep->seq_id, v);
        if (st == SEAL_OK_ACCEPTED) accepted[i] = true, n_acc++;
        else if (st == SEAL_OK_REJECTED) n_rej++;
    }

    /* Prime accepted commit places with their exact prompt context on live Laid VRAM (zero take_back),
     * then commit only externally-sealed accepted proposals! Rejected proposals touch zero Simplex state. */
    Heard out = {0};
    for (size_t i = 0; i < n_prompts; i++) {
        if (!accepted[i]) continue;
        size_t pl = i % places;
        simplex_retire_places(m, &pl, 1);
        for (size_t j = 0; j < prompt_lens[i]; j++) {
            size_t sym_p = (size_t)prompts[i][j];
            simplex_moment(m, 1, &pl, &sym_p, &out);
        }
    }
    size_t committed_syms = field_commit_laid(&f, m);

    if (stats_out) {
        stats_out->prompts = n_prompts;
        stats_out->accepted = n_acc;
        stats_out->rejected = n_rej;
        stats_out->committed = committed_syms;
    }

    free(reply_buf), free(accepted), free(fidx), free(pos), free(emitted), free(ep_idx);
    field_free(&f);
    if (laid_here) {
        Card *c = m->laid.card;
        simplex_lay(m, NULL);
        if (!a->card) card_close(c);
    }
}

/* ---- Stage 37: Per-Fiber ObligationLedger, Modality-Agnostic BoundaryFace & Full-Holarchy Field Play --------------------- */

static size_t led_unit_first_sym(const Holarchy *h, size_t u) {
    const Level *L = &h->lv[0];
    if (u >= L->n_units || !L->unit_node[u]) return NONE;
    size_t x = L->unit_node[u];
    while (L->runs.node[x].parent) x = L->runs.node[x].parent;
    return L->runs.node[x].sym;
}

static size_t led_unit_count(const Holarchy *h, size_t u) {
    const Level *L = &h->lv[0];
    if (u >= L->n_units) return 0;
    size_t nd = L->unit_node[u];
    return nd && nd < h->counted_cap ? h->ended[nd] : 0;
}

static size_t led_pair_lookup(const ResOpPair *map, size_t n, size_t key) {
    for (size_t i = 0; i < n; i++) if (map[i].open_key == key) return map[i].close_unit;
    return NONE;
}

bool athena_is_learned_rest(const Athena *a, size_t sym) {
    if (!a || sym == NONE) return false;
    if ((a->reg.settled || a->reg.any) && a->reg.rest && sym < a->reg.kinds && a->reg.rest[sym]) return true;
    for (size_t k = 0; k < a->st.n_kept; k++) {
        const Try *t = &a->st.tries[a->st.kept[k]];
        if (!t->dead && t->read == READ_PLACED && t->base && t->rest == sym) return true;
    }
    if (a->line && sym == a->line) return true;
    if (a->h.res.built && a->h.n && a->h.res.n_op_close) {
        const Level *L = &a->h.lv[0];
        for (size_t i = 0; i < a->h.res.n_op_close; i++) {
            if (!resonance_op_certified(&a->h.res, a->h.res.op_close_map[i].open_key)) continue;
            size_t cu = a->h.res.op_close_map[i].close_unit;
            if (cu < L->n_units && L->unit_node[cu] && !L->runs.node[L->unit_node[cu]].parent &&
                L->runs.node[L->unit_node[cu]].sym == sym)
                return true;
        }
    }
    return false;
}

static bool led_unit_is_sep(const Holarchy *h, size_t u) {
    const Level *L = &h->lv[0];
    if (u >= L->n_units || !L->unit_node[u] || !h->n_cut0) return false;
    size_t nd = L->unit_node[u];
    if (L->runs.node[nd].parent) return false;
    size_t s = L->runs.node[nd].sym;
    return s < h->n_cut0 && h->cut0[s] == CUT_SEP;
}

static bool led_unit_is_rest(const Athena *a, size_t u) {
    const Level *L = &a->h.lv[0];
    if (u >= L->n_units || !L->unit_node[u]) return false;
    size_t nd = L->unit_node[u];
    if (L->runs.node[nd].parent) return false;
    return athena_is_learned_rest(a, L->runs.node[nd].sym);
}

static bool led_is_certified_close_op(const FiberedResonance *r, size_t u) { return resonance_op_certified(r, u); }

void obligation_ledger_init(ObligationLedger *led) {
    if (!led) return;
    memset(led, 0, sizeof *led);
    led->live_expected_close = NONE, led->step_rest = NONE, led->live_boundary_closed = true;
}

void obligation_ledger_reset(ObligationLedger *led) {
    if (!led) return;
    RelObligation *saved = led->rel;
    size_t cap = led->rel_cap;
    memset(led, 0, sizeof *led);
    led->rel = saved, led->rel_cap = cap, led->live_expected_close = NONE, led->step_rest = NONE, led->live_boundary_closed = true;
}

void obligation_ledger_free(ObligationLedger *led) {
    if (!led) return;
    free(led->rel), memset(led, 0, sizeof *led);
}

static void led_sync_live_boundary(ObligationLedger *led, const Athena *a, size_t last_sym) {
    const Holarchy *h = &a->h;
    const FiberedResonance *r = &h->res;
    if (!r->built || !r->live_ready || r->ep_len < (1 + 1)) {
        led->live_open_depth = 0;
        led->live_expected_close = NONE;
        led->live_silence_wins = false;
        led->live_boundary_closed = true;
        return;
    }
    size_t n = r->ep_len;
    const size_t *ep = r->ep_units;
    size_t op_th = r->op_lm_th ? r->op_lm_th : (1 + 1 + 1 + 1);
    bool add_rest = athena_is_learned_rest(a, last_sym) && !led_unit_is_rest(a, ep[n - 1]);
    size_t pn = n + (add_rest ? 1 : 0);
    size_t *proj = nought(pn, sizeof *proj);
    size_t base_unseen = r->live.n + 1;
    /* Only project a genuine low-frequency entity cue to live_coincide — never overwrite an operator! */
    size_t cue_u = NONE;
    for (size_t i = n; i > 0; i--) {
        size_t u = ep[i - 1];
        if (led_unit_is_rest(a, u)) break;
        if (!led_unit_is_sep(h, u) && u != r->idle_unit && led_unit_count(h, u) < op_th) {
            cue_u = u;
            break;
        }
    }
    for (size_t i = 0; i < n; i++) {
        size_t u = ep[i];
        if (cue_u != NONE && u == cue_u) proj[i] = r->live_coincide;
        else if (led_unit_is_rest(a, u)) proj[i] = r->live_rest;
        else if (led_unit_is_sep(h, u) || led_unit_count(h, u) >= op_th) {
            size_t cid = coset_of(&h->cosets, u);
            proj[i] = 1 + (cid != NONE && cid < r->live_k ? cid : 0);
        } else {
            size_t first_idx = i;
            for (size_t j = 0; j < i; j++) if (ep[j] == u) { first_idx = j; break; }
            proj[i] = base_unseen + first_idx;
        }
    }
    if (add_rest) proj[n] = r->live_rest;
    LiveBoundary lb = {0};
    live_boundary_face(&r->live, proj, pn, true, &lb);
    /* Only policy-backed Live (live_preserve) certifies nested delimiter pairs; plain Live
     * refines by equal episode counts, so read its silence/boundary closure without treating
     * co-frequent words as unclosed brackets. */
    led->live_open_depth = r->live.policy ? lb.open_depth : 0;
    led->live_expected_close = r->live.policy ? lb.expected_close : NONE;
    led->live_silence_wins = lb.silence_wins;
    led->live_boundary_closed = r->live.policy ? lb.boundary_closed : (lb.reply == NONE);
    free(proj);
}

static void led_sync_relational(ObligationLedger *led, const Athena *a, size_t last_sym, bool in_reply) {
    const Holarchy *h = &a->h;
    const FiberedResonance *r = &h->res;
    if (!r->built || !h->n) return;
    size_t prev_open = led->rel_open;
    led->n_rel = 0;
    const size_t *ep = r->ep_units;
    size_t n = r->ep_len;
    size_t op_th = r->op_lm_th ? r->op_lm_th : (1 + 1 + 1 + 1);
    bool tail_rest = athena_is_learned_rest(a, last_sym);

    size_t c0 = 0;
    while (c0 < n) {
        if (led_unit_is_rest(a, ep[c0])) { c0++; continue; }
        size_t c1 = c0;
        while (c1 < n && !led_unit_is_rest(a, ep[c1])) c1++;
        bool closed = (c1 < n) || tail_rest;

        size_t open_op = NONE, open_pos = NONE, exp_cl = NONE, close_pos = NONE, close_u = NONE;
        for (size_t i = c0; i < c1; i++) {
            size_t u = ep[i];
            if (led_unit_is_sep(h, u) || u == r->idle_unit) continue;
            bool is_close = led_is_certified_close_op(r, u);
            if (close_u == NONE && is_close) close_u = u, close_pos = i;
            if (!is_close && open_op == NONE) {
                for (size_t j = 0; j < r->n_op_unit; j++) {
                    const ResOpPair *pr = &r->op_unit_map[j];
                    if (pr->open_key == u && resonance_op_certified(r, pr->close_unit) &&
                        (pr->hits << (1 + 1)) >= pr->total * (1 + 1 + 1)) {
                        open_op = u, open_pos = i, exp_cl = pr->close_unit;
                        break;
                    }
                }
            }
        }
        bool matched_close = false;
        if (close_u != NONE) {
            for (size_t pass = 0; pass < (1 + 1) && !matched_close; pass++) {
                for (size_t k = 0; k < led->n_rel; k++) {
                    RelObligation *ob = &led->rel[k];
                    if (ob->resolved) continue;
                    if (!pass && ob->close_op != NONE && ob->close_op != close_u) continue;
                    bool a_pre = false, b_pre = false, a_post = false, b_post = false;
                    for (size_t i = c0; i < c1; i++) {
                        if (i < close_pos) {
                            if (ep[i] == ob->ent_a) a_pre = true;
                            if (ep[i] == ob->ent_b) b_pre = true;
                        } else if (i > close_pos) {
                            if (ep[i] == ob->ent_a) a_post = true;
                            if (ep[i] == ob->ent_b) b_post = true;
                        }
                    }
                    if (!a_pre && !b_pre) continue;
                    matched_close = true;
                    if (b_pre && !a_pre) led->rel_cue_b = true, led->rel_cue_known = true;
                    else if (a_pre && !b_pre) led->rel_cue_b = false, led->rel_cue_known = true;
                    bool matched_return = (a_pre && b_post) || (b_pre && a_post);
                    if (matched_return && closed) { ob->resolved = true; break; }
                }
            }
            /* Retroactive exchange witness: certified close_u after an unseen opening verb. */
            if (!matched_close && c0) {
                size_t cue_u = NONE;
                for (size_t i = close_pos; i > c0; i--) {
                    size_t u = ep[i - 1];
                    if (!led_unit_is_sep(h, u) && u != r->idle_unit && led_unit_count(h, u) < op_th) { cue_u = u; break; }
                }
                if (cue_u != NONE) {
                    size_t p1 = c0, ent_a = NONE;
                    while (p1 > 0 && ent_a == NONE) {
                        while (p1 > 0 && led_unit_is_rest(a, ep[p1 - 1])) p1--;
                        size_t p0 = p1;
                        while (p0 > 0 && !led_unit_is_rest(a, ep[p0 - 1])) p0--;
                        bool has_cue = false;
                        for (size_t i = p0; i < p1; i++) if (ep[i] == cue_u) { has_cue = true; break; }
                        if (has_cue) {
                            for (size_t i = p0; i < p1; i++) {
                                size_t u = ep[i];
                                if (u != cue_u && !led_unit_is_sep(h, u) && u != r->idle_unit && led_unit_count(h, u) < op_th) {
                                    ent_a = u;
                                    break;
                                }
                            }
                        }
                        p1 = p0;
                    }
                    if (ent_a != NONE) {
                        bool a_post = false;
                        for (size_t i = close_pos + 1; i < c1; i++) if (ep[i] == ent_a) { a_post = true; break; }
                        led->rel = room_for(led->rel, &led->rel_cap, led->n_rel + 1, sizeof *led->rel);
                        size_t cr = led_pair_lookup(r->op_close_map, r->n_op_close, close_u);
                        led->rel[led->n_rel++] = (RelObligation){NONE, close_u, cr, ent_a, cue_u, a_post && closed};
                        matched_close = true;
                    }
                }
            }
        }
        if (!matched_close && close_u == NONE && open_op != NONE && open_pos != NONE) {
            size_t ent_a = NONE, ent_b = NONE;
            for (size_t i = c0; i < c1; i++) {
                size_t u = ep[i];
                if (u == open_op || u == r->idle_unit || led_unit_is_sep(h, u) || led_unit_is_rest(a, u) || led_unit_count(h, u) >= op_th) continue;
                if (i < open_pos && ent_a == NONE) ent_a = u;
                else if (i > open_pos && u != ent_a) ent_b = u;
            }
            if (ent_a != NONE && ent_b != NONE) {
                led->rel = room_for(led->rel, &led->rel_cap, led->n_rel + 1, sizeof *led->rel);
                led->rel[led->n_rel++] = (RelObligation){open_op, exp_cl, led_pair_lookup(r->op_close_map, r->n_op_close, exp_cl), ent_a, ent_b, false};
            }
        }
        c0 = c1;
    }

    size_t new_open = 0;
    for (size_t k = 0; k < led->n_rel; k++) if (!led->rel[k].resolved) new_open++;
    if (in_reply && new_open < prev_open) led->just_discharged_rel = true, led->discharged += prev_open - new_open;
    if (led->n_rel > led->opened) led->opened = led->n_rel;
    led->rel_open = new_open;
}

void obligation_ledger_observe(ObligationLedger *led, const Athena *a, size_t sym, bool in_reply) {
    if (!led || !a) return;
    led->just_closed_delim = led->just_discharged_step = led->just_discharged_rel = false;
    if (in_reply) led->reply_syms++;
    size_t prev_dd = led->delim_depth, cur_dd = (!a->made.bare && a->cs.n_place && a->cs.here < a->cs.n_place) ? a->cs.place[a->cs.here].n_word : 0;
    if (cur_dd > prev_dd) led->opened += cur_dd - prev_dd;
    else if (cur_dd < prev_dd) { led->just_closed_delim = true; if (in_reply) led->discharged += prev_dd - cur_dd; }
    led->delim_depth = cur_dd;
    if (!in_reply) led->prompt_delim_depth = cur_dd;

    /* Placed arithmetic calculation cavity: only open when Steps actively foretells a placed calculation. */
    if (!a->made.bare && a->st.n_kept) {
        if (led->step_open && sym == led->step_rest) {
            led->step_open = false, led->step_rest = NONE, led->just_discharged_step = true;
            if (in_reply) led->discharged++;
        } else if (!led->step_open && a->st.n_place) {
            size_t pred = steps_said_at(&a->st, a->st.here);
            if (pred != NONE) {
                for (size_t k = 0; k < a->st.n_kept; k++) {
                    const Try *t = &a->st.tries[a->st.kept[k]];
                    if (!t->dead && t->read == READ_PLACED && t->base && pred != t->rest &&
                        (!a->h.n_cut0 || t->reveal >= a->h.n_cut0 || a->h.cut0[t->reveal] == CUT_SEP)) {
                        led->step_open = true, led->step_rest = t->rest, led->opened++;
                        break;
                    }
                }
            }
        }
    }
    led->sensory_open = a->made.sight && a->rings.reading;
    const FiberedResonance *r = &a->h.res;
    if (in_reply && sym != NONE && !athena_is_learned_rest(a, sym)) {
        bool is_sep = a->h.n_cut0 && sym < a->h.n_cut0 && a->h.cut0[sym] == CUT_SEP;
        bool is_idle = r->built && r->idle_unit != NONE && sym == led_unit_first_sym(&a->h, r->idle_unit);
        if (!is_sep && !is_idle) led->content_units++;
    }
    if (r->built && a->h.n && (r->ep_len != led->last_ep_len || athena_is_learned_rest(a, sym))) {
        led_sync_relational(led, a, sym, in_reply);
        led_sync_live_boundary(led, a, sym);
        led->last_ep_len = r->ep_len;
    }
}

static void led_apportion_tilt(size_t *drive, size_t np, size_t wave, size_t lp) {
    if (!drive || !np || lp >= np || !wave) return;
    size_t max_d = drive[lp];
    for (size_t p = 0; p < np; p++)
        if (drive[p] > max_d) max_d = drive[p];
    if (!max_d) return;
    /* Give the certified unresolved obligation's next symbol clear calibrated dominance (2^16 x max_d)
     * even against a stale single-clause target_unit boost, while strictly preserving full support
     * (>= 1 on every active port) and exact W = 2^32 wave conservation. */
    unsigned __int128 lp_w = (unsigned __int128)max_d << HOLD_FRACTION;
    unsigned __int128 tot = 0;
    for (size_t p = 0; p < np; p++) {
        if (!drive[p]) continue;
        tot += p == lp ? lp_w : (unsigned __int128)drive[p];
    }
    if (!tot) return;
    size_t given = 0;
    for (size_t p = 0; p < np; p++) {
        if (!drive[p]) continue;
        unsigned __int128 w = p == lp ? lp_w : (unsigned __int128)drive[p];
        size_t d = (size_t)((w * wave) / tot);
        if (!d) d = 1;
        drive[p] = d, given += d;
    }
    if (given < wave) drive[lp] += wave - given;
    else if (given > wave) {
        size_t ex = given - wave;
        if (drive[lp] > ex) drive[lp] -= ex;
    }
}

bool obligation_ledger_apply_cue(const ObligationLedger *led, const Athena *a, size_t *drive, size_t np) {
    if (!led || !a || !drive || !np || !led->rel_open || !a->h.n) return false;
    const Holarchy *h = &a->h;
    const FiberedResonance *r = &h->res;
    if (!r->built) return false;
    const Level *L = &h->lv[0];
    const Simplex *m0 = &L->m;
    if (m0->n_ports != np) return false;

    size_t at = L->places[h->here].at;
    bool at_rest = at && !L->runs.node[at].parent && athena_is_learned_rest(a, L->runs.node[at].sym);
    bool at_idle = at && r->idle_unit != NONE && L->runs.node[at].n == r->idle_unit;
    bool at_sep = at && !L->runs.node[at].parent && L->runs.node[at].sym < h->n_cut0 &&
                  h->cut0[L->runs.node[at].sym] == CUT_SEP;
    size_t idle_sym = r->idle_unit != NONE ? led_unit_first_sym(h, r->idle_unit) : NONE;

    /* Immediately after closing rest ('.'), emit learned idle separator (' ') before next clause cue. */
    if (at_rest && idle_sym != NONE && idle_sym < m0->port_of_len && m0->port_of[idle_sym] != NONE) {
        size_t lp = m0->port_of[idle_sym];
        if (lp < np && drive[lp]) {
            led_apportion_tilt(drive, np, m0->wave, lp);
            return true;
        }
    }

    /* Inspect trailing clause after last rest in ep_units to match active unresolved obligation. */
    size_t c0 = r->ep_len;
    while (c0 > 0 && !led_unit_is_rest(a, r->ep_units[c0 - 1])) c0--;
    const RelObligation *ob = NULL;
    size_t cue_u = NONE, ret_u = NONE;
    for (size_t k = 0; k < led->n_rel && !ob; k++) {
        if (led->rel[k].resolved) continue;
        for (size_t i = c0; i < r->ep_len; i++) {
            if (r->ep_units[i] == led->rel[k].ent_b) { ob = &led->rel[k], cue_u = ob->ent_b, ret_u = ob->ent_a; break; }
            if (r->ep_units[i] == led->rel[k].ent_a) { ob = &led->rel[k], cue_u = ob->ent_a, ret_u = ob->ent_b; break; }
        }
    }
    if (!ob) {
        for (size_t k = 0; k < led->n_rel; k++)
            if (!led->rel[k].resolved) { ob = &led->rel[k]; break; }
        if (!ob) return false;
        cue_u = led->rel_cue_known ? (led->rel_cue_b ? ob->ent_b : ob->ent_a) : ob->ent_b;
        ret_u = cue_u == ob->ent_b ? ob->ent_a : ob->ent_b;
    }

    bool has_cue = false, has_op = false;
    for (size_t i = c0; i < r->ep_len; i++) {
        if (r->ep_units[i] == cue_u) has_cue = true;
        if (ob->close_op != NONE && r->ep_units[i] == ob->close_op) has_op = true;
    }

    size_t target_u = NONE, end_sym = idle_sym;
    if (!has_cue) {
        /* Only initiate a new return clause at a clean clause boundary, never mid-sentence. */
        if (r->target_unit != NONE || c0 < r->ep_len) return false;
        target_u = cue_u;
    } else if (!has_op && ob->close_op != NONE) {
        if (r->target_unit != NONE) return false;
        target_u = ob->close_op;
    } else if (has_cue && has_op) {
        /* If Resonance already targets the live unresolved partner, defer to it cleanly;
         * only intervene when Live targeted NONE or a stale already-discharged entity! */
        if (r->target_unit == ret_u) return false;
        target_u = ret_u;
        end_sym = ob->close_rest != NONE ? led_unit_first_sym(h, ob->close_rest) : NONE;
    }
    if (target_u == NONE || target_u >= L->n_units || !L->unit_node[target_u]) return false;

    size_t sp_cap = (size_t)1 << (1 + 1 + 1 + 1 + 1 + 1);
    size_t csp[1 << (1 + 1 + 1 + 1 + 1 + 1)], tsp[1 << (1 + 1 + 1 + 1 + 1 + 1)];
    size_t clen = 0;
    if (at && !at_sep && !at_idle && !at_rest) {
        for (size_t z = at; z && clen < sp_cap; z = L->runs.node[z].parent) csp[clen++] = L->runs.node[z].sym;
        for (size_t i = 0; i < (clen >> 1); i++) {
            size_t tmp = csp[i];
            csp[i] = csp[clen - 1 - i], csp[clen - 1 - i] = tmp;
        }
    }
    size_t tlen = holarchy_spell(h, 0, target_u, tsp, sp_cap);
    if (!tlen || clen > tlen) return false;
    for (size_t i = 0; i < clen; i++) if (csp[i] != tsp[i]) return false;
    size_t nxt = clen < tlen ? tsp[clen] : end_sym;
    if (nxt == NONE || nxt >= m0->port_of_len || m0->port_of[nxt] == NONE) return false;
    size_t lp = m0->port_of[nxt];
    if (lp >= np || !drive[lp]) return false;
    led_apportion_tilt(drive, np, m0->wave, lp);
    return true;
}

bool athena_boundary_face_stop(const Athena *a, const ObligationLedger *led, size_t last_sym,
                               const size_t *next_drive, size_t np) {
    if (!a || !led || !led->reply_syms) return false;
    /* Never stop while any learned cavity (bracket, relational, calculation, sensory, Live frame) is open. */
    if (led->delim_depth || led->rel_open || led->step_open || led->sensory_open ||
        (!led->n_rel && led->live_open_depth))
        return false;
    bool is_rest = pin_stack_context_rest(a, NULL, last_sym, next_drive, np);
    if (led->just_discharged_rel || led->just_discharged_step) return true;
    if (led->just_closed_delim && led->prompt_delim_depth && led->discharged) return true;
    if (is_rest && led->content_units) {
        if (!led->opened && led->content_units <= 1 && next_drive && np && a->h.n) {
            size_t W = a->h.lv[0].m.wave, max_d = 0, best_p = 0;
            for (size_t p = 0; p < np; p++)
                if (next_drive[p] > max_d) max_d = next_drive[p], best_p = p;
            size_t bsym = best_p < a->h.lv[0].m.n_ports ? a->h.lv[0].m.port_sym[best_p] : NONE;
            if (max_d >= (W >> 1) && bsym != NONE && !athena_is_learned_rest(a, bsym)) return false;
        }
        return true;
    }
    return false;
}

/* ---- Stage 40: Lightweight Incremental Copy-on-Write Cursor for O(K*T) Multi-Fiber Field Rollouts ---- */

typedef struct {
    Stretch head;
    size_t *ring, ring_cap;
    Held *node;
    size_t node_cap;
} StretchSnap;

typedef struct {
    size_t *act, *act_w, act_len, act_cap;
    size_t *prev, *prev_w, prev_len, prev_cap;
    size_t *chain, chain_len, chain_cap;
    word *places;
    size_t n_places, places_cap, remainder, most_flow, heard_flow;
    StretchSnap *st;
    size_t n_st;
    bool flow_valid;
} WaveSnap;

typedef struct {
    size_t lv, parent, sym;
    Spelling old_sp;
    size_t *old_kids, *old_syms;
    size_t old_n_nodes, old_n_kid, old_n_gone, old_gone_top;
    size_t old_root_sym;
    bool has_root_sym, check_kid;
    size_t unit_node, old_unit_n, old_n_units;
    bool has_unit_n;
} RunsUndoEntry;

typedef struct {
    RunsUndoEntry *at;
    size_t n, cap;
} RunsUndo;

static _Thread_local RunsUndo *tls_runs_undo;

static void set_rollout_probe(Athena *a, bool on) {
    Holarchy *h = &a->h;
    h->rollout_probe = on;
    for (size_t k = 0; k < h->n; k++) h->lv[k].m.rollout_probe = on;
    h->coset_m.rollout_probe = on;
    h->res.quot_m.rollout_probe = on;
}

static void runs_undo_push_node(RunsUndo *u, const Holarchy *h, size_t lv, size_t parent, size_t sym) {
    const Level *L = &h->lv[lv];
    const Runs *R = &L->runs;
    if (parent >= R->n_nodes || runs_find(R, parent, sym) != NONE) return;
    u->at = room_for(u->at, &u->cap, u->n + 1, sizeof *u->at);
    RunsUndoEntry e = {0};
    e.lv = lv, e.parent = parent, e.sym = sym;
    e.old_sp = R->node[parent];
    e.old_n_nodes = R->n_nodes, e.old_n_kid = R->n_kid;
    e.old_n_gone = R->n_gone;
    e.old_gone_top = R->n_gone ? R->gone[R->n_gone - 1] : NONE;
    e.check_kid = true;
    if (e.old_sp.kid_len) {
        e.old_kids = nought(e.old_sp.kid_len, sizeof *e.old_kids);
        memcpy(e.old_kids, R->kid + e.old_sp.kid_off, e.old_sp.kid_len * sizeof *e.old_kids);
        if (R->symbols) {
            e.old_syms = nought(e.old_sp.kid_len, sizeof *e.old_syms);
            memcpy(e.old_syms, R->symbols + e.old_sp.kid_off, e.old_sp.kid_len * sizeof *e.old_syms);
        }
    }
    if (R->flat_root && !parent) {
        e.has_root_sym = true;
        e.old_root_sym = sym < R->root_cap ? R->root_kid[sym] : 0;
    }
    u->at[u->n++] = e;
}

static void runs_undo_before_step(RunsUndo *u, const Holarchy *h, size_t sym) {
    if (!u || !h || !h->n) return;
    const Level *L = &h->lv[0];
    const Runs *R = &L->runs;
    size_t cur = L->places[h->here].at;
    if (cur && cur < R->n_nodes && R->node[cur].n == NONE) {
        u->at = room_for(u->at, &u->cap, u->n + 1, sizeof *u->at);
        RunsUndoEntry e = {0};
        e.lv = 0, e.has_unit_n = true, e.unit_node = cur;
        e.old_unit_n = R->node[cur].n, e.old_n_units = L->n_units;
        u->at[u->n++] = e;
    }
    runs_undo_push_node(u, h, 0, 0, sym);
    if (cur) runs_undo_push_node(u, h, 0, cur, sym);
}

static void runs_undo_rollback(RunsUndo *u, Holarchy *h) {
    if (!u) return;
    while (u->n) {
        RunsUndoEntry *e = &u->at[--u->n];
        Level *L = &h->lv[e->lv];
        Runs *R = &L->runs;
        if (e->has_unit_n && e->unit_node < R->n_nodes && R->node[e->unit_node].n != e->old_unit_n) {
            R->node[e->unit_node].n = e->old_unit_n;
            if (L->n_units > e->old_n_units) L->n_units = e->old_n_units;
        }
        if (e->check_kid && e->parent < R->n_nodes) {
            Spelling *sp = &R->node[e->parent];
            if (sp->kid_len != e->old_sp.kid_len || sp->kid_off != e->old_sp.kid_off || sp->kid_cap != e->old_sp.kid_cap) {
                *sp = e->old_sp;
                if (e->old_sp.kid_len && e->old_kids)
                    memcpy(R->kid + e->old_sp.kid_off, e->old_kids, e->old_sp.kid_len * sizeof *e->old_kids);
                if (e->old_sp.kid_len && e->old_syms && R->symbols)
                    memcpy(R->symbols + e->old_sp.kid_off, e->old_syms, e->old_sp.kid_len * sizeof *e->old_syms);
                if (e->has_root_sym && e->sym < R->root_cap) R->root_kid[e->sym] = e->old_root_sym;
                if (R->n_gone < e->old_n_gone && R->gone && R->n_gone + 1 == e->old_n_gone) {
                    R->gone[R->n_gone] = e->old_gone_top;
                    R->n_gone = e->old_n_gone;
                }
                if (R->n_nodes > e->old_n_nodes) R->n_nodes = e->old_n_nodes;
                if (R->n_kid > e->old_n_kid) R->n_kid = e->old_n_kid;
            }
        }
        free(e->old_kids), free(e->old_syms);
        e->old_kids = e->old_syms = NULL;
    }
}

static void runs_undo_free(RunsUndo *u) {
    if (!u) return;
    for (size_t i = 0; i < u->n; i++) free(u->at[i].old_kids), free(u->at[i].old_syms);
    free(u->at);
    memset(u, 0, sizeof *u);
}

typedef struct {
    Reach head;
    size_t *hist, hist_cap, *regs, regs_cap, *stretch, stretch_cap, *text, text_cap, *begun, begun_cap;
    span *own;
    size_t own_cap, published;
    Observation *recent_at;
    size_t recent_at_cap;
    span *recent_bits, *recent_spare;
    size_t recent_bits_cap, recent_spare_cap;
    bool valid;
} ReachSnap;

typedef struct {
    WaveSnap *lv, coset_w, quot_w;
    Run *lv_run;
    size_t n_lv, coset_last, last_unit;
    bool say_began, prompt_anchored, target_dirty;
    size_t *mu_unit, *mu_prompt, *mu_macro, *mu_macro_prompt, *ep_units, *lend_at;
    size_t n_sheets, n_macro, ep_len, ep_cap, n_lend, lend_cap;
    size_t target_unit, close_unit, target_cert_q16, last_sheet, up_w_low, up_w_ord, up_w_str;
    Open *cs_word;
    size_t cs_n_word, cs_word_cap, cs_clock;
    size_t *st_line, st_line_cap, st_n_line, st_prop, st_pred, st_pos;
    ReachSnap reg;
    JointSnap joint;
    PinStack pins;
    bool has_pins;
    RunsUndo runs_undo;
    ObligationLedger led;
} AthenaRolloutSnap;

static void row_snap_save(size_t **dst, size_t *cap, const Row *r) {
    if (!r->n) return;
    *dst = room_for(*dst, cap, r->n, sizeof **dst);
    memcpy(*dst, r->at, r->n * sizeof **dst);
}

static void row_snap_load(Row *r, const size_t *src, size_t n) {
    r->n = n;
    if (!n) return;
    r->at = room_for(r->at, &r->cap, n, sizeof *r->at);
    memcpy(r->at, src, n * sizeof *r->at);
}

static void stretch_snap_save(StretchSnap *d, const Stretch *s) {
    d->head = *s;
    if (s->ring && s->ring_cap) {
        d->ring = room_for(d->ring, &d->ring_cap, s->ring_cap, sizeof *d->ring);
        memcpy(d->ring, s->ring, s->ring_cap * sizeof *d->ring);
    }
    if (s->node && s->n_node) {
        d->node = room_for(d->node, &d->node_cap, s->n_node, sizeof *d->node);
        memcpy(d->node, s->node, s->n_node * sizeof *d->node);
    }
}

static void stretch_snap_load(const StretchSnap *d, Stretch *s) {
    size_t *r = s->ring, rcap = s->ring_cap;
    Held *nd = s->node;
    size_t ncap = s->node_cap;
    *s = d->head;
    s->ring = r, s->ring_cap = rcap, s->node = nd, s->node_cap = ncap;
    if (d->head.ring && d->head.ring_cap) {
        s->ring = room_for(s->ring, &s->ring_cap, d->head.ring_cap, sizeof *s->ring);
        memcpy(s->ring, d->ring, d->head.ring_cap * sizeof *s->ring);
    }
    if (d->head.node && d->head.n_node) {
        s->node = room_for(s->node, &s->node_cap, d->head.n_node, sizeof *s->node);
        memcpy(s->node, d->node, d->head.n_node * sizeof *s->node);
    }
}

static void wave_snap_save(WaveSnap *w, const Simplex *s) {
    w->act_len = s->act_len, w->prev_len = s->prev_len, w->chain_len = s->chain_len;
    w->n_places = s->n_places, w->remainder = s->remainder;
    w->most_flow = s->most_flow, w->heard_flow = s->heard_flow, w->flow_valid = s->flow_valid;
    if (s->act_len) {
        size_t oc = w->act_cap;
        w->act = room_for(w->act, &w->act_cap, s->act_len, sizeof *w->act);
        if (w->act_cap != oc) w->act_w = resized(w->act_w, w->act_cap, sizeof *w->act_w);
        memcpy(w->act, s->act_list, s->act_len * sizeof *w->act);
        for (size_t i = 0; i < s->act_len; i++) w->act_w[i] = s->v_wave ? s->v_wave[s->act_list[i]] : 0;
    }
    if (s->prev_len) {
        size_t oc = w->prev_cap;
        w->prev = room_for(w->prev, &w->prev_cap, s->prev_len, sizeof *w->prev);
        if (w->prev_cap != oc) w->prev_w = resized(w->prev_w, w->prev_cap, sizeof *w->prev_w);
        memcpy(w->prev, s->prev_list, s->prev_len * sizeof *w->prev);
        for (size_t i = 0; i < s->prev_len; i++) w->prev_w[i] = s->prev_wave ? s->prev_wave[s->prev_list[i]] : 0;
    }
    if (s->chain_len) { w->chain = room_for(w->chain, &w->chain_cap, s->chain_len, sizeof *w->chain); memcpy(w->chain, s->chain, s->chain_len * sizeof *w->chain); }
    if (s->n_places) { w->places = room_for(w->places, &w->places_cap, s->n_places, sizeof *w->places); memcpy(w->places, s->places, s->n_places * sizeof *w->places); }
    if (w->n_st != s->n_stretch) {
        for (size_t j = 0; j < w->n_st; j++) free(w->st[j].ring), free(w->st[j].node);
        free(w->st), w->st = s->n_stretch ? nought(s->n_stretch, sizeof *w->st) : NULL, w->n_st = s->n_stretch;
    }
    for (size_t j = 0; j < s->n_stretch; j++) stretch_snap_save(&w->st[j], &s->stretch[j]);
}

static void bf_unset_bit(BitField *b, size_t idx) {
    size_t wi = idx / SPAN_PLACES;
    if (wi < b->words) b->w[wi] &= ~((span)1 << (idx % SPAN_PLACES));
}

static void wave_snap_load(const WaveSnap *w, Simplex *s) {
    for (size_t i = 0; i < s->act_len; i++) {
        bf_unset_bit(&s->act_v, s->act_list[i]);
        if (s->v_wave) s->v_wave[s->act_list[i]] = 0;
    }
    for (size_t i = 0; i < s->prev_len; i++) {
        bf_unset_bit(&s->prev_act_v, s->prev_list[i]);
        if (s->prev_wave) s->prev_wave[s->prev_list[i]] = 0;
    }
    if (w->act_len) {
        s->act_list = room_for(s->act_list, &s->act_cap, w->act_len, sizeof *s->act_list);
        memcpy(s->act_list, w->act, w->act_len * sizeof *s->act_list);
        for (size_t i = 0; i < w->act_len; i++) {
            bf_set(&s->act_v, w->act[i]);
            if (s->v_wave) s->v_wave[w->act[i]] = w->act_w[i];
        }
    }
    if (w->prev_len) {
        s->prev_list = room_for(s->prev_list, &s->prev_cap, w->prev_len, sizeof *s->prev_list);
        memcpy(s->prev_list, w->prev, w->prev_len * sizeof *s->prev_list);
        for (size_t i = 0; i < w->prev_len; i++) {
            bf_set(&s->prev_act_v, w->prev[i]);
            if (s->prev_wave) s->prev_wave[w->prev[i]] = w->prev_w[i];
        }
    }
    if (w->chain_len) { s->chain = room_for(s->chain, &s->chain_cap, w->chain_len, sizeof *s->chain); memcpy(s->chain, w->chain, w->chain_len * sizeof *s->chain); }
    if (w->n_places) { s->places = room_for(s->places, &s->places_cap, w->n_places, sizeof *s->places); memcpy(s->places, w->places, w->n_places * sizeof *s->places); }
    for (size_t j = 0; j < w->n_st && j < s->n_stretch; j++) stretch_snap_load(&w->st[j], &s->stretch[j]);
    for (size_t j = 0; j < s->n_lent; j++) s->lent[j].len = 0, s->lent[j].total = 0, s->lent[j].held = 0, s->lent[j].escape = false;
    s->n_told = 0;
    s->act_len = w->act_len, s->prev_len = w->prev_len, s->chain_len = w->chain_len;
    s->n_places = w->n_places, s->remainder = w->remainder;
    s->most_flow = w->most_flow, s->heard_flow = w->heard_flow, s->flow_valid = false;
}

static void wave_snap_free(WaveSnap *w) {
    for (size_t j = 0; j < w->n_st; j++) free(w->st[j].ring), free(w->st[j].node);
    free(w->st), free(w->act), free(w->act_w), free(w->prev), free(w->prev_w), free(w->chain), free(w->places);
}

static void led_copy(ObligationLedger *dst, const ObligationLedger *src) {
    RelObligation *buf = dst->rel;
    size_t cap = dst->rel_cap;
    *dst = *src;
    dst->rel = buf, dst->rel_cap = cap;
    if (src->n_rel) {
        dst->rel = room_for(dst->rel, &dst->rel_cap, src->n_rel, sizeof *dst->rel);
        memcpy(dst->rel, src->rel, src->n_rel * sizeof *dst->rel);
    }
}

static void athena_snap_save_full(AthenaRolloutSnap *sn, const Athena *a, const ObligationLedger *led, const PinStack *ps) {
    const Holarchy *h = &a->h;
    const FiberedResonance *r = &h->res;
    if (sn->n_lv != h->n) {
        for (size_t k = 0; k < sn->n_lv; k++) wave_snap_free(&sn->lv[k]);
        free(sn->lv), free(sn->lv_run);
        sn->lv = nought(h->n, sizeof *sn->lv), sn->lv_run = nought(h->n, sizeof *sn->lv_run), sn->n_lv = h->n;
    }
    for (size_t k = 0; k < h->n; k++) wave_snap_save(&sn->lv[k], &h->lv[k].m), sn->lv_run[k] = h->lv[k].places[h->here];
    wave_snap_save(&sn->coset_w, &h->coset_m), wave_snap_save(&sn->quot_w, &r->quot_m);
    sn->coset_last = h->coset_last, sn->last_unit = h->last_unit, sn->say_began = h->say_began;
    sn->prompt_anchored = r->prompt_anchored, sn->target_dirty = r->target_dirty;
    sn->target_unit = r->target_unit, sn->close_unit = r->close_unit, sn->target_cert_q16 = r->target_cert_q16, sn->last_sheet = r->last_sheet;
    sn->up_w_low = r->up_w_low, sn->up_w_ord = r->up_w_ord, sn->up_w_str = r->up_w_str;
    if (r->n_sheets && r->mu_unit) {
        if (sn->n_sheets != r->n_sheets) {
            free(sn->mu_unit), free(sn->mu_prompt);
            sn->mu_unit = nought(r->n_sheets, sizeof *sn->mu_unit);
            sn->mu_prompt = nought(r->n_sheets, sizeof *sn->mu_prompt);
            sn->n_sheets = r->n_sheets;
        }
        memcpy(sn->mu_unit, r->mu_unit, r->n_sheets * sizeof *sn->mu_unit);
        if (r->mu_prompt) memcpy(sn->mu_prompt, r->mu_prompt, r->n_sheets * sizeof *sn->mu_prompt);
    }
    if (r->n_macro && r->mu_macro) {
        if (sn->n_macro != r->n_macro) {
            free(sn->mu_macro), free(sn->mu_macro_prompt);
            sn->mu_macro = nought(r->n_macro, sizeof *sn->mu_macro);
            sn->mu_macro_prompt = nought(r->n_macro, sizeof *sn->mu_macro_prompt);
            sn->n_macro = r->n_macro;
        }
        memcpy(sn->mu_macro, r->mu_macro, r->n_macro * sizeof *sn->mu_macro);
        if (r->mu_macro_prompt) memcpy(sn->mu_macro_prompt, r->mu_macro_prompt, r->n_macro * sizeof *sn->mu_macro_prompt);
    }
    sn->ep_len = r->ep_len;
    if (r->ep_len) { sn->ep_units = room_for(sn->ep_units, &sn->ep_cap, r->ep_len, sizeof *sn->ep_units); memcpy(sn->ep_units, r->ep_units, r->ep_len * sizeof *sn->ep_units); }
    if (h->places && h->here < h->n_places) {
        const Lendings *ld = &h->places[h->here];
        sn->n_lend = ld->n_lending;
        if (ld->n_lending) {
            sn->lend_at = room_for(sn->lend_at, &sn->lend_cap, ld->n_lending, sizeof *sn->lend_at);
            for (size_t j = 0; j < ld->n_lending; j++) sn->lend_at[j] = ld->lending[j].at;
        }
    } else sn->n_lend = 0;
    if (!a->made.bare && a->cs.n_place && a->cs.here < a->cs.n_place) {
        const Word *cw = &a->cs.place[a->cs.here];
        sn->cs_n_word = cw->n_word, sn->cs_clock = cw->clock;
        if (cw->n_word) { sn->cs_word = room_for(sn->cs_word, &sn->cs_word_cap, cw->n_word, sizeof *sn->cs_word); memcpy(sn->cs_word, cw->word, cw->n_word * sizeof *sn->cs_word); }
    }
    if (!a->made.bare && a->st.n_place && a->st.here < a->st.n_place) {
        const Course *cp = &a->st.place[a->st.here];
        sn->st_n_line = cp->n_line, sn->st_prop = cp->proposed, sn->st_pred = cp->prediction, sn->st_pos = cp->position;
        if (cp->n_line && cp->line) {
            sn->st_line = room_for(sn->st_line, &sn->st_line_cap, cp->n_line, sizeof *sn->st_line);
            memcpy(sn->st_line, cp->line, cp->n_line * sizeof *sn->st_line);
        }
    }
    if (a->made.bound && a->reg.n_reach && a->reg.here < a->reg.n_reach) {
        const Reach *g = &a->reg.reach[a->reg.here];
        sn->reg.valid = true, sn->reg.head = *g, sn->reg.published = a->reg.published;
        row_snap_save(&sn->reg.hist, &sn->reg.hist_cap, &g->hist);
        row_snap_save(&sn->reg.regs, &sn->reg.regs_cap, &g->regs);
        row_snap_save(&sn->reg.stretch, &sn->reg.stretch_cap, &g->stretch);
        row_snap_save(&sn->reg.text, &sn->reg.text_cap, &g->text);
        row_snap_save(&sn->reg.begun, &sn->reg.begun_cap, &g->begun);
        if (g->own.words && g->own.w) {
            sn->reg.own = room_for(sn->reg.own, &sn->reg.own_cap, g->own.words, sizeof *sn->reg.own);
            memcpy(sn->reg.own, g->own.w, g->own.words * sizeof *sn->reg.own);
        }
        if (g->recent.n && g->recent.at) {
            sn->reg.recent_at = room_for(sn->reg.recent_at, &sn->reg.recent_at_cap, g->recent.n, sizeof *sn->reg.recent_at);
            memcpy(sn->reg.recent_at, g->recent.at, g->recent.n * sizeof *sn->reg.recent_at);
        }
        if (g->recent.bits.words && g->recent.bits.w) {
            sn->reg.recent_bits = room_for(sn->reg.recent_bits, &sn->reg.recent_bits_cap, g->recent.bits.words, sizeof *sn->reg.recent_bits);
            memcpy(sn->reg.recent_bits, g->recent.bits.w, g->recent.bits.words * sizeof *sn->reg.recent_bits);
        }
        if (g->recent.spare.words && g->recent.spare.w) {
            sn->reg.recent_spare = room_for(sn->reg.recent_spare, &sn->reg.recent_spare_cap, g->recent.spare.words, sizeof *sn->reg.recent_spare);
            memcpy(sn->reg.recent_spare, g->recent.spare.w, g->recent.spare.words * sizeof *sn->reg.recent_spare);
        }
    } else sn->reg.valid = false;
    joint_snap_free(&sn->joint);
    joint_snap_take(&a->joint, &sn->joint);
    if (ps) {
        if (!sn->pins.body) pin_stack_init(&sn->pins);
        pin_stack_copy(&sn->pins, ps);
        sn->has_pins = true;
    } else sn->has_pins = false;
    if (led) led_copy(&sn->led, led);
}

static void athena_snap_save(AthenaRolloutSnap *sn, const Athena *a, const ObligationLedger *led) {
    athena_snap_save_full(sn, a, led, NULL);
}

static void athena_snap_load_full(AthenaRolloutSnap *sn, Athena *a, ObligationLedger *led, PinStack *ps) {
    Holarchy *h = &a->h;
    FiberedResonance *r = &h->res;
    runs_undo_rollback(&sn->runs_undo, h);
    for (size_t k = 0; k < sn->n_lv && k < h->n; k++) {
        wave_snap_load(&sn->lv[k], &h->lv[k].m);
        h->lv[k].places[h->here] = sn->lv_run[k];
        h->lv[k].at = sn->lv_run[k].at, h->lv[k].held = sn->lv_run[k].held;
        h->lv[k].prev = sn->lv_run[k].prev, h->lv[k].turned = sn->lv_run[k].turned;
    }
    wave_snap_load(&sn->coset_w, &h->coset_m), wave_snap_load(&sn->quot_w, &r->quot_m);
    h->coset_last = sn->coset_last, h->last_unit = sn->last_unit, h->say_began = sn->say_began;
    r->prompt_anchored = sn->prompt_anchored, r->target_dirty = sn->target_dirty;
    r->target_unit = sn->target_unit, r->close_unit = sn->close_unit, r->target_cert_q16 = sn->target_cert_q16, r->last_sheet = sn->last_sheet;
    r->up_w_low = sn->up_w_low, r->up_w_ord = sn->up_w_ord, r->up_w_str = sn->up_w_str;
    r->up_cached = false, r->last_up_active = false;
    if (sn->n_sheets && sn->n_sheets == r->n_sheets && r->mu_unit) {
        memcpy(r->mu_unit, sn->mu_unit, sn->n_sheets * sizeof *r->mu_unit);
        if (r->mu_live) memcpy(r->mu_live, sn->mu_unit, sn->n_sheets * sizeof *r->mu_live);
        if (r->mu_prompt && sn->mu_prompt) memcpy(r->mu_prompt, sn->mu_prompt, sn->n_sheets * sizeof *r->mu_prompt);
    }
    if (sn->n_macro && sn->n_macro == r->n_macro && r->mu_macro) {
        memcpy(r->mu_macro, sn->mu_macro, sn->n_macro * sizeof *r->mu_macro);
        if (r->mu_macro_prompt && sn->mu_macro_prompt) memcpy(r->mu_macro_prompt, sn->mu_macro_prompt, sn->n_macro * sizeof *r->mu_macro_prompt);
    }
    r->ep_len = sn->ep_len;
    if (sn->ep_len) { r->ep_units = room_for(r->ep_units, &r->ep_cap, sn->ep_len, sizeof *r->ep_units); memcpy(r->ep_units, sn->ep_units, sn->ep_len * sizeof *r->ep_units); }
    if (h->places && h->here < h->n_places && sn->n_lend) {
        Lendings *ld = &h->places[h->here];
        for (size_t j = 0; j < sn->n_lend && j < ld->n_lending; j++) ld->lending[j].at = sn->lend_at[j];
    }
    if (!a->made.bare && a->cs.n_place && a->cs.here < a->cs.n_place) {
        Word *cw = &a->cs.place[a->cs.here];
        cw->n_word = sn->cs_n_word, cw->clock = sn->cs_clock;
        if (sn->cs_n_word) { cw->word = room_for(cw->word, &cw->word_cap, sn->cs_n_word, sizeof *cw->word); memcpy(cw->word, sn->cs_word, sn->cs_n_word * sizeof *cw->word); }
    }
    if (!a->made.bare && a->st.n_place && a->st.here < a->st.n_place) {
        Course *cp = &a->st.place[a->st.here];
        cp->n_line = sn->st_n_line, cp->proposed = sn->st_prop, cp->prediction = sn->st_pred, cp->position = sn->st_pos;
        if (cp->indexed) {
            for (size_t i = 0; i < cp->positions_cap; i++) cp->positions[i].n = 0;
            cp->indexed = 0;
        }
        if (sn->st_n_line && sn->st_line) {
            cp->line = room_for(cp->line, &cp->line_cap, sn->st_n_line, sizeof *cp->line);
            memcpy(cp->line, sn->st_line, sn->st_n_line * sizeof *cp->line);
        }
    }
    if (sn->reg.valid && a->made.bound && a->reg.n_reach && a->reg.here < a->reg.n_reach) {
        Reach *g = &a->reg.reach[a->reg.here];
        Row hist = g->hist, regs = g->regs, stretch = g->stretch, text = g->text, begun = g->begun;
        BitField own = g->own;
        Recent recent = g->recent;
        PreReach pre = g->pre;
        *g = sn->reg.head;
        g->hist = hist, g->regs = regs, g->stretch = stretch, g->text = text, g->begun = begun;
        g->own = own, g->recent = recent, g->pre = pre, g->pre.active = false;
        row_snap_load(&g->hist, sn->reg.hist, sn->reg.head.hist.n);
        row_snap_load(&g->regs, sn->reg.regs, sn->reg.head.regs.n);
        row_snap_load(&g->stretch, sn->reg.stretch, sn->reg.head.stretch.n);
        row_snap_load(&g->text, sn->reg.text, sn->reg.head.text.n);
        row_snap_load(&g->begun, sn->reg.begun, sn->reg.head.begun.n);
        bf_clear(&g->own);
        if (sn->reg.head.own.words && sn->reg.own) {
            g->own.w = room_for(g->own.w, &g->own.cap, sn->reg.head.own.words, sizeof *g->own.w);
            g->own.words = sn->reg.head.own.words;
            memcpy(g->own.w, sn->reg.own, sn->reg.head.own.words * sizeof *g->own.w);
        }
        g->recent.tick = sn->reg.head.recent.tick;
        g->recent.n = sn->reg.head.recent.n;
        if (sn->reg.head.recent.n && sn->reg.recent_at) {
            g->recent.at = room_for(g->recent.at, &g->recent.cap, sn->reg.head.recent.n, sizeof *g->recent.at);
            memcpy(g->recent.at, sn->reg.recent_at, sn->reg.head.recent.n * sizeof *g->recent.at);
        }
        bf_clear(&g->recent.bits);
        if (sn->reg.head.recent.bits.words && sn->reg.recent_bits) {
            g->recent.bits.w = room_for(g->recent.bits.w, &g->recent.bits.cap, sn->reg.head.recent.bits.words, sizeof *g->recent.bits.w);
            g->recent.bits.words = sn->reg.head.recent.bits.words;
            memcpy(g->recent.bits.w, sn->reg.recent_bits, sn->reg.head.recent.bits.words * sizeof *g->recent.bits.w);
        }
        bf_clear(&g->recent.spare);
        if (sn->reg.head.recent.spare.words && sn->reg.recent_spare) {
            g->recent.spare.w = room_for(g->recent.spare.w, &g->recent.spare.cap, sn->reg.head.recent.spare.words, sizeof *g->recent.spare.w);
            g->recent.spare.words = sn->reg.head.recent.spare.words;
            memcpy(g->recent.spare.w, sn->reg.recent_spare, sn->reg.head.recent.spare.words * sizeof *g->recent.spare.w);
        }
        a->reg.published = sn->reg.published;
    }
    joint_snap_restore(&a->joint, &sn->joint);
    if (ps && sn->has_pins) pin_stack_copy(ps, &sn->pins);
    if (led) led_copy(led, &sn->led);
}

static void athena_snap_load(AthenaRolloutSnap *sn, Athena *a, ObligationLedger *led) {
    athena_snap_load_full(sn, a, led, NULL);
}

static void athena_snap_free(AthenaRolloutSnap *sn) {
    for (size_t k = 0; k < sn->n_lv; k++) wave_snap_free(&sn->lv[k]);
    free(sn->lv), free(sn->lv_run), wave_snap_free(&sn->coset_w), wave_snap_free(&sn->quot_w);
    free(sn->mu_unit), free(sn->mu_prompt), free(sn->mu_macro), free(sn->mu_macro_prompt);
    free(sn->ep_units), free(sn->lend_at), free(sn->cs_word), free(sn->st_line);
    free(sn->reg.hist), free(sn->reg.regs), free(sn->reg.stretch), free(sn->reg.text), free(sn->reg.begun), free(sn->reg.own);
    free(sn->reg.recent_at), free(sn->reg.recent_bits), free(sn->reg.recent_spare);
    joint_snap_free(&sn->joint);
    pin_stack_free(&sn->pins);
    runs_undo_free(&sn->runs_undo);
    obligation_ledger_free(&sn->led);
    memset(sn, 0, sizeof *sn);
}

static void *pin_ops_snap_take(Athena *a, const PinStack *ps) {
    AthenaRolloutSnap *sn = nought(1, sizeof *sn);
    athena_snap_save_full(sn, a, NULL, ps);
    return sn;
}

static void pin_ops_snap_restore(Athena *a, PinStack *ps, const void *snap) {
    union { const void *c; AthenaRolloutSnap *m; } u = {.c = snap};
    athena_snap_load_full(u.m, a, NULL, ps);
}

static void pin_ops_snap_free(void *snap) {
    AthenaRolloutSnap *sn = snap;
    if (!sn) return;
    athena_snap_free(sn);
    free(sn);
}

static size_t pin_ops_probe_drive(Athena *a, const PinStack *ps, size_t *drive, size_t cap) {
    size_t got = holarchy_probe_drive(&a->h, drive, cap);
    if (got == a->h.lv[0].m.n_ports && ps) (void)pin_stack_apply_drive(ps, a, drive, got);
    return got;
}

static void pin_ops_step_sym(Athena *a, PinStack *ps, size_t sym) {
    if (tls_runs_undo) runs_undo_before_step(tls_runs_undo, &a->h, sym);
    Choice ch = {.symbol = sym};
    holarchy_clamp(&a->h, &ch);
    if (ps) pin_stack_observe(ps, a, sym, true);
}

static size_t pin_ops_wave_suscept_q16(const size_t *drive, size_t np, size_t wave) {
    size_t mean_q16 = 0;
    return simplex_wave_susceptibility(drive, np, wave, &mean_q16);
}

size_t athena_reply_beam(Athena *a, unsigned char *out, size_t cap,
                         ObligationLedger *led, size_t k_beam, AthenaReplyStats *stats_out) {
    if (stats_out) memset(stats_out, 0, sizeof *stats_out);
    if (!a || !a->h.n || !cap) return 0;
    ObligationLedger local_led;
    ObligationLedger *L = led;
    if (!L) obligation_ledger_init(&local_led), L = &local_led;
    PinStack ps;
    pin_stack_init(&ps);
    bool was_asking = a->h.asking;
    if (!was_asking) holarchy_ask(&a->h, true);
    if (a->h.res.enabled) resonance_ensure(&a->h);

    PinRolloutOps ops = {
        .snap_take = pin_ops_snap_take,
        .snap_restore = pin_ops_snap_restore,
        .snap_free = pin_ops_snap_free,
        .probe_drive = pin_ops_probe_drive,
        .step_sym = pin_ops_step_sym,
        .wave_suscept_q16 = pin_ops_wave_suscept_q16,
    };

    size_t np_cap = a->h.lv[0].m.n_ports + 1;
    size_t *drv = nought(np_cap, sizeof *drv);
    size_t emitted = 0, forks = 0;
    bool stopped = false;
    for (size_t step = 0; step < cap; step++) {
        size_t np = a->h.lv[0].m.n_ports;
        if (!np) break;
        if (np > np_cap) np_cap = np, drv = resized(drv, np_cap, sizeof *drv);
        size_t got = holarchy_probe_drive(&a->h, drv, np_cap);
        size_t sym = NONE;
        bool cued = got == np && (obligation_ledger_apply_cue(L, a, drv, np) || pin_stack_apply_drive(&ps, a, drv, np));
        if (cued) {
            size_t y = simplex_pick_of(&a->h.lv[0].m, drv, np);
            sym = y < np ? a->h.lv[0].m.port_sym[y] : NONE;
            if (sym != NONE) { Choice ch = {.symbol = sym}; holarchy_clamp(&a->h, &ch); }
        } else if (got == np && k_beam > 1) {
            bool forked = false;
            RunsUndo ru = {0};
            set_rollout_probe(a, true);
            tls_runs_undo = &ru;
            sym = pin_circulate_select(a, &ps, &ops, drv, np, k_beam, cap - step, &forked);
            tls_runs_undo = NULL;
            runs_undo_rollback(&ru, &a->h);
            runs_undo_free(&ru);
            set_rollout_probe(a, false);
            if (forked) forks++;
            if (sym != NONE) { Choice ch = {.symbol = sym}; holarchy_clamp(&a->h, &ch); }
        } else {
            sym = athena_say(a);
        }
        if (sym == NONE) break;
        if (out) out[emitted] = (unsigned char)(sym < ((size_t)1 << CHAR_BIT) ? sym : 0);
        emitted++;
        pin_stack_observe(&ps, a, sym, true);
        obligation_ledger_observe(L, a, sym, true);
        size_t np2 = a->h.lv[0].m.n_ports;
        if (np2 > np_cap) np_cap = np2, drv = resized(drv, np_cap, sizeof *drv);
        size_t got2 = np2 ? holarchy_probe_drive(&a->h, drv, np_cap) : 0;
        bool pin_stop = pin_stack_should_close(&ps, a, sym, got2 == np2 ? drv : NULL, np2);
        bool led_stop = athena_boundary_face_stop(a, L, sym, got2 == np2 ? drv : NULL, np2);
        if (pin_stop || led_stop) { stopped = true; break; }
    }
    free(drv);
    pin_stack_free(&ps);
    if (!was_asking) holarchy_ask(&a->h, false);
    if (stats_out) {
        stats_out->emitted = emitted, stats_out->opened = L->opened, stats_out->discharged = L->discharged;
        stats_out->rel_open = L->rel_open, stats_out->delim_depth = L->delim_depth;
        stats_out->forks = forks, stats_out->stopped_by_face = stopped;
    }
    if (!led) obligation_ledger_free(&local_led);
    return emitted;
}

size_t athena_reply(Athena *a, unsigned char *out, size_t cap,
                    ObligationLedger *led, AthenaReplyStats *stats_out) {
    return athena_reply_beam(a, out, cap, led, 0, stats_out);
}

typedef struct {
    Athena *a;
    const unsigned char *const *prompts;
    const size_t *prompt_lens;
    const size_t *ep_prompt;
    const size_t *ep_ids;
    size_t n_eps;
    size_t active_ep;
} HolarchyCommitCtx;

static void holarchy_commit_sink(void *ctx, const FieldCommit *c) {
    HolarchyCommitCtx *hc = ctx;
    if (c->sub_seq == 0 && c->episode_id) {
        if (hc->active_ep != NONE) holarchy_close(&hc->a->h);
        size_t pi = NONE;
        for (size_t i = 0; i < hc->n_eps; i++)
            if (hc->ep_ids[i] == c->episode_id) { pi = hc->ep_prompt[i]; break; }
        if (pi != NONE) {
            holarchy_reset(&hc->a->h);
            for (size_t j = 0; j < hc->prompt_lens[pi]; j++) athena_hear(hc->a, (size_t)hc->prompts[pi][j]);
        }
        hc->active_ep = c->episode_id;
    }
    athena_hear(hc->a, c->sym);
}

void athena_play_holarchy(Athena *a, const unsigned char *const *prompts, const size_t *prompt_lens,
                          size_t n_prompts, size_t k_candidates, size_t max_reply, bool reweigh,
                          AthenaPlayJudge judge, const void *judge_ctx, AthenaHolarchyPlayStats *stats_out) {
    if (stats_out) memset(stats_out, 0, sizeof *stats_out);
    if (!a || !prompts || !prompt_lens || !n_prompts || !max_reply || !a->h.n) return;
    if (!k_candidates) k_candidates = 1;
    Simplex *m0 = &a->h.lv[0].m;
    if (!m0->n_ports) return;
    bool use_laid = m0->laid.card != NULL;
    if (!use_laid) simplex_restore(m0);
    if (a->h.res.enabled) resonance_ensure(&a->h);

    Card *fc = use_laid ? m0->laid.card : (a->card ? a->card : card_here());
    Field f;
    field_init(&f, fc);
    if (use_laid) field_attach_laid(&f, m0);
    else field_snap_freeze(&f, m0);

    size_t places = a->made.places ? a->made.places : 1;
    size_t L = hold_product(n_prompts, k_candidates, "holarchy play lanes");
    size_t *set_ids = nought(n_prompts, sizeof *set_ids);
    size_t *fidx = nought(L, sizeof *fidx);
    size_t *f_prompt = nought(L, sizeof *f_prompt);
    size_t *pos = nought(L, sizeof *pos);
    size_t *emitted = nought(L, sizeof *emitted);
    size_t *ep_idx = nought(L, sizeof *ep_idx);
    bool *done = nought(L, sizeof *done);
    unsigned char *replies = nought(hold_product(L, max_reply + 1, "play replies"), sizeof *replies);
    ObligationLedger *leds = nought(L, sizeof *leds);

    for (size_t p = 0; p < n_prompts; p++) {
        set_ids[p] = field_proposal_set_begin(&f, p % places);
        for (size_t c = 0; c < k_candidates; c++) {
            size_t li = p * k_candidates + c;
            size_t lid = li + 1;
            size_t idx = field_fiber_add(&f, m0, lid, p % places, FIBER_PROBE);
            field_fiber_set_proposal_set(&f, idx, set_ids[p]);
            fidx[li] = idx;
            f_prompt[li] = p;
            ep_idx[li] = NONE;
            obligation_ledger_init(&leds[li]);
        }
    }

    /* Phase 1: FIBER_PROBE prompts across all L parallel lanes on field.card.c or zero-copy Laid VRAM. */
    size_t max_plen = 0;
    for (size_t p = 0; p < n_prompts; p++) if (prompt_lens[p] > max_plen) max_plen = prompt_lens[p];
    size_t field_steps = 0;
    for (size_t step = 0; step < max_plen; step++) {
        for (size_t li = 0; li < L; li++) {
            size_t p = f_prompt[li];
            if (pos[li] < prompt_lens[p])
                field_fiber_set_mode(&f, fidx[li], FIBER_PROBE, (size_t)prompts[p][pos[li]]);
            else
                field_fiber_set_mode(&f, fidx[li], FIBER_NAVIGATE, 0);
        }
        if (use_laid) field_step_laid(&f, m0);
        else field_step(&f);
        field_steps++;
        for (size_t li = 0; li < L; li++)
            if (pos[li] < prompt_lens[f_prompt[li]]) pos[li]++;
    }

    /* Initialize all fibers cleanly to canonical greedy MAP; candidates c = 1..k-1 carry an exact
     * deterministic fork-branch rank (zero RNG, zero hash constants). */
    size_t *branch_rank = nought(L, sizeof *branch_rank);
    size_t *top_p = nought(k_candidates + 1, sizeof *top_p);
    size_t *top_d = nought(k_candidates + 1, sizeof *top_d);
    for (size_t p = 0; p < n_prompts; p++) {
        for (size_t c = 0; c < k_candidates; c++) {
            size_t li = p * k_candidates + c;
            Fiber *fb = &f.fibers[fidx[li]];
            fb->remainder = 0, fb->root_cursor = 0, fb->spill_len = 0;
            branch_rank[li] = c;
        }
    }

    size_t stopped_face = 0;
    if (use_laid) {
        /* Zero-copy Laid VRAM Phase 2: step all L parallel fibers directly against resident Laid Simplex. */
        for (size_t step = 0; step < max_reply; step++) {
            bool any_active = false;
            for (size_t li = 0; li < L; li++) {
                if (done[li]) {
                    field_fiber_set_mode(&f, fidx[li], FIBER_NAVIGATE, 0);
                    field_fiber_set_ext_drive(&f, fidx[li], NULL, 0);
                    continue;
                }
                any_active = true;
                Fiber *fb = &f.fibers[fidx[li]];
                if (branch_rank[li]) {
                    size_t stride = m0->wave / (k_candidates + 1);
                    fb->remainder = m0->wave + hold_product(branch_rank[li], stride, "laid branch");
                    branch_rank[li] = 0;
                }
                field_fiber_set_ext_drive(&f, fidx[li], NULL, 0);
                field_fiber_set_mode(&f, fidx[li], FIBER_PROPOSE, 0);
            }
            if (!any_active) break;
            field_step_laid(&f, m0), field_steps++;
            for (size_t li = 0; li < L; li++) {
                if (done[li]) continue;
                const Fiber *fb = &f.fibers[fidx[li]];
                if (ep_idx[li] == NONE) ep_idx[li] = fb->active_episode;
                size_t sym = fb->out_sym;
                if (sym == NONE) { done[li] = true; continue; }
                unsigned char *rb = replies + li * (max_reply + 1);
                rb[emitted[li]++] = (unsigned char)(sym < ((size_t)1 << CHAR_BIT) ? sym : 0);
                obligation_ledger_observe(&leds[li], a, sym, true);
                if (athena_boundary_face_stop(a, &leds[li], sym, NULL, 0))
                    done[li] = true, stopped_face++;
            }
        }
    } else {
        /* CPU/snapshot Phase 2: FIBER_PROPOSE governed by full-Holarchy calibrated ext_drive + ObligationLedger + BoundaryFace. */
        size_t n_lv = a->h.n;
        size_t *sv_rem = nought(n_lv, sizeof *sv_rem);
        size_t *sv_npl = nought(n_lv, sizeof *sv_npl);
        word **sv_pl = nought(n_lv, sizeof *sv_pl);
        for (size_t k = 0; k < n_lv; k++) {
            const Simplex *mk_s = &a->h.lv[k].m;
            sv_rem[k] = mk_s->remainder;
            sv_npl[k] = mk_s->n_places;
            if (mk_s->n_places) {
                sv_pl[k] = nought(mk_s->n_places, sizeof *sv_pl[k]);
                memcpy(sv_pl[k], mk_s->places, mk_s->n_places * sizeof *sv_pl[k]);
            }
        }
        size_t np = m0->n_ports;
        size_t *drv = nought(np + 1, sizeof *drv);
        size_t fork_thr = m0->wave >> (1 + 1 + 1 + 1 + 1 + 1 + 1);
        bool was_asking = a->h.asking;
        if (!was_asking) holarchy_ask(&a->h, true);

        AthenaRolloutSnap *snaps = nought(k_candidates, sizeof *snaps);
        RunsUndo prompt_undo = {0};
        for (size_t p = 0; p < n_prompts; p++) {
            for (size_t li = 0; li < L; li++) {
                field_fiber_set_mode(&f, fidx[li], FIBER_NAVIGATE, 0);
                field_fiber_set_ext_drive(&f, fidx[li], NULL, 0);
            }
            size_t li0 = p * k_candidates;
            holarchy_reset(&a->h), obligation_ledger_reset(&leds[li0]);
            for (size_t j = 0; j < prompt_lens[p]; j++) {
                size_t sy = (size_t)prompts[p][j];
                athena_hear(a, sy), obligation_ledger_observe(&leds[li0], a, sy, false);
            }
            (void)holarchy_probe_drive(&a->h, drv, np);
            athena_snap_save(&snaps[0], a, &leds[li0]);
            for (size_t c = 1; c < k_candidates; c++) {
                athena_snap_load(&snaps[0], a, &leds[li0 + c]);
                athena_snap_save(&snaps[c], a, &leds[li0 + c]);
            }
            set_rollout_probe(a, true);
            for (size_t step = 0; step < max_reply; step++) {
                bool any_active = false;
                for (size_t c = 0; c < k_candidates; c++) {
                    size_t li = li0 + c;
                    if (done[li]) {
                        field_fiber_set_mode(&f, fidx[li], FIBER_NAVIGATE, 0);
                        field_fiber_set_ext_drive(&f, fidx[li], NULL, 0);
                        continue;
                    }
                    any_active = true;
                    athena_snap_load(&snaps[c], a, &leds[li]);
                    size_t got = holarchy_probe_drive(&a->h, drv, np);
                    Fiber *fb = &f.fibers[fidx[li]];
                    fb->remainder = 0, fb->root_cursor = 0, fb->spill_len = 0;
                    if (got == np) {
                        (void)obligation_ledger_apply_cue(&leds[li], a, drv, np);
                        if (branch_rank[li]) {
                            size_t n_top = 0;
                            for (size_t q = 0; q < np; q++) {
                                size_t dq = drv[q];
                                if (dq < fork_thr) continue;
                                size_t ins = n_top;
                                while (ins > 0 && dq > top_d[ins - 1]) ins--;
                                if (ins < k_candidates) {
                                    size_t lim = n_top < k_candidates ? n_top : k_candidates - 1;
                                    for (size_t s = lim; s > ins; s--) top_p[s] = top_p[s - 1], top_d[s] = top_d[s - 1];
                                    top_p[ins] = q, top_d[ins] = dq;
                                    if (n_top < k_candidates) n_top++;
                                }
                            }
                            if (n_top > 1) {
                                if (branch_rank[li] < n_top) {
                                    size_t tp = top_p[branch_rank[li]], lo = 0;
                                    for (size_t q = 0; q < tp; q++) lo += drv[q];
                                    fb->remainder = m0->wave + lo + (drv[tp] >> 1), branch_rank[li] = 0;
                                } else branch_rank[li] -= (n_top - 1);
                            }
                        }
                        field_fiber_set_ext_drive(&f, fidx[li], drv, np);
                    } else {
                        field_fiber_set_ext_drive(&f, fidx[li], NULL, 0);
                    }
                    field_fiber_set_mode(&f, fidx[li], FIBER_PROPOSE, 0);
                }
                if (!any_active) break;
                field_step(&f), field_steps++;
                for (size_t c = 0; c < k_candidates; c++) {
                    size_t li = li0 + c;
                    if (done[li]) continue;
                    const Fiber *fb = &f.fibers[fidx[li]];
                    if (ep_idx[li] == NONE) ep_idx[li] = fb->active_episode;
                    size_t sym = fb->out_sym;
                    if (sym == NONE) { done[li] = true; continue; }
                    unsigned char *rb = replies + li * (max_reply + 1);
                    rb[emitted[li]++] = (unsigned char)(sym < ((size_t)1 << CHAR_BIT) ? sym : 0);
                    athena_snap_load(&snaps[c], a, &leds[li]);
                    runs_undo_before_step(&prompt_undo, &a->h, sym);
                    Choice ch = {.symbol = sym};
                    holarchy_clamp(&a->h, &ch);
                    obligation_ledger_observe(&leds[li], a, sym, true);
                    size_t got2 = holarchy_probe_drive(&a->h, drv, np);
                    athena_snap_save(&snaps[c], a, &leds[li]);
                    if (athena_boundary_face_stop(a, &leds[li], sym, got2 == np ? drv : NULL, np))
                        done[li] = true, stopped_face++;
                }
            }
            set_rollout_probe(a, false);
            runs_undo_rollback(&prompt_undo, &a->h);
        }
        runs_undo_free(&prompt_undo);
        for (size_t c = 0; c < k_candidates; c++) athena_snap_free(&snaps[c]);
        free(snaps);
        holarchy_reset(&a->h);
        for (size_t k = 0; k < n_lv; k++) a->h.lv[k].places[a->h.here] = (Run){0};
        if (!was_asking) holarchy_ask(&a->h, false);
        holarchy_reset(&a->h);
        for (size_t k = 0; k < n_lv; k++) {
            Simplex *mk_s = &a->h.lv[k].m;
            simplex_restore(mk_s);
            mk_s->remainder = sv_rem[k];
            mk_s->n_places = sv_npl[k];
            if (sv_npl[k]) {
                mk_s->places = room_for(mk_s->places, &mk_s->places_cap, sv_npl[k], sizeof *mk_s->places);
                memcpy(mk_s->places, sv_pl[k], sv_npl[k] * sizeof *mk_s->places);
                free(sv_pl[k]);
            }
        }
        free(sv_pl), free(sv_npl), free(sv_rem);
        free(drv);
    }

    /* Phase 3: External authority judges each prompt's proposal set; PROV_EXTERNAL closes each set atomically. */
    size_t auth_id = L + 1 + 1;
    size_t n_acc = 0, n_rej = 0, n_exp = 0;
    size_t *ep_ids = nought(L, sizeof *ep_ids);
    size_t *ep_prompt = nought(L, sizeof *ep_prompt);
    size_t n_ep_map = 0;
    size_t prev_verified = a->n_verified;
    for (size_t p = 0; p < n_prompts; p++) {
        size_t win_ep_id = 0;
        for (size_t c = 0; c < k_candidates; c++) {
            size_t li = p * k_candidates + c;
            if (ep_idx[li] == NONE || ep_idx[li] >= f.n_episodes) continue;
            const FiberEpisode *ep = &f.episodes[ep_idx[li]];
            ep_ids[n_ep_map] = ep->episode_id;
            ep_prompt[n_ep_map] = p;
            n_ep_map++;
            if (win_ep_id) continue;
            unsigned char *rb = replies + li * (max_reply + 1);
            rb[emitted[li]] = 0;
            bool ok = judge ? judge(judge_ctx, prompts[p], prompt_lens[p], rb, emitted[li]) : false;
            if (ok) {
                win_ep_id = ep->episode_id;
                (void)athena_verified_record(a, prompts[p], prompt_lens[p], rb, emitted[li]);
            }
        }
        SealStatus st = field_proposal_set_close(&f, PROV_EXTERNAL, auth_id, set_ids[p], win_ep_id);
        if (st == SEAL_OK_ACCEPTED) n_acc++, n_rej += k_candidates - 1;
        else if (st == SEAL_OK_EXPIRED) n_exp++, n_rej += k_candidates;
    }

    /* Phase 4: Canonical barrier-checked commit via field_commit_with onto FULL Athena (L0..Lk + all organs). */
    size_t committed = 0;
    if (f.n_pending) {
        if (use_laid) athena_unlay(a);
        HolarchyCommitCtx hctx = {a, prompts, prompt_lens, ep_prompt, ep_ids, n_ep_map, NONE};
        committed = field_commit_with(&f, holarchy_commit_sink, &hctx);
        if (hctx.active_ep != NONE) holarchy_close(&a->h);
        if (committed && a->n_verified > prev_verified && a->verified_consolidated <= prev_verified)
            a->verified_consolidated = a->n_verified;
    }
    if (reweigh && committed && !a->st.reading) athena_weigh(a);

    if (stats_out) {
        stats_out->prompts = n_prompts;
        stats_out->candidates = L;
        stats_out->proposal_sets = n_prompts;
        stats_out->accepted = n_acc;
        stats_out->rejected = n_rej;
        stats_out->expired = n_exp;
        stats_out->committed_syms = committed;
        stats_out->stopped_by_face = stopped_face;
        stats_out->field_steps = field_steps;
    }

    for (size_t li = 0; li < L; li++) obligation_ledger_free(&leds[li]);
    free(leds), free(replies), free(done), free(ep_idx), free(emitted), free(pos), free(f_prompt), free(fidx);
    free(set_ids), free(ep_ids), free(ep_prompt), free(branch_rank), free(top_p), free(top_d);
    field_free(&f);
    if (!use_laid && !a->card) card_close(fc);
}

size_t athena_play_sparse_upper(Athena *a, size_t n_fibers, size_t steps, size_t *out_units) {
    if (!a || a->h.n <= 1 || !n_fibers || !steps) return 0;
    athena_unlay(a);
    Simplex *m1 = &a->h.lv[1].m;
    if (!m1->n_ports) return 0;
    simplex_restore(m1);
    Card *fc = a->card ? a->card : card_here();
    Field f;
    field_init(&f, fc);
    field_set_sparse(&f, true);
    field_snap_freeze(&f, m1);
    size_t stride = m1->wave / (n_fibers + 1);
    for (size_t i = 0; i < n_fibers; i++) {
        size_t idx = field_fiber_add(&f, m1, i + 1, 0, FIBER_NAVIGATE);
        if (i) {
            f.fibers[idx].remainder = m1->wave + (hold_product(i, stride, "sparse rem") & (m1->wave - 1));
            f.fibers[idx].root_cursor = 0;
            f.fibers[idx].spill_len = 0;
        }
    }
    field_step_many(&f, steps);
    size_t valid = 0;
    for (size_t i = 0; i < n_fibers; i++) {
        size_t sym = f.fibers[i].out_sym;
        if (out_units) out_units[i] = sym;
        if (sym != NONE) valid++;
    }
    field_free(&f);
    if (!a->card) card_close(fc);
    return valid;
}

static size_t measure_answer_surprise_q16(Athena *a, const unsigned char *prompt, size_t pl,
                                          const unsigned char *w, size_t wl) {
    if (!a || !a->h.n || !wl) return 0;
    bool was_asking = a->h.asking;
    if (!was_asking) holarchy_ask(&a->h, true);
    holarchy_reset(&a->h);
    for (size_t j = 0; j < pl; j++) athena_hear(a, (size_t)prompt[j]);
    size_t w_lg = hold_lg(a->h.lv[0].m.wave);
    size_t one = (size_t)1 << HOLD_FRACTION;
    size_t bits = 0;
    for (size_t j = 0; j < wl; j++) {
        athena_hear(a, (size_t)w[j]);
        size_t fl = a->h.lv[0].m.heard_flow;
        bits += fl ? (w_lg > hold_lg(fl) ? w_lg - hold_lg(fl) : 0) : (w_lg + one);
    }
    if (!was_asking) holarchy_ask(&a->h, false);
    return bits;
}

/* Epoch 2 (L30_PLAY_ANSWERED_ACT: AnsweredAct.lean + HolonicWorldReturnDeposit.lean):
 * Generate drafts read-only under holarchy_ask(true), query world w = W(d), halt on Gamma = 0
 * with zero self-credit on misses, and deposit structured world consequences (prompt, w)
 * while measuring pre/post loop-closure surprise drop (delta_lnz_q16). */
void athena_play_answered(Athena *a,
                          const unsigned char *const *prompts, const size_t *prompt_lens,
                          size_t n_prompts, size_t k_candidates, size_t max_reply,
                          bool reweigh, AthenaWorldReturn world, const void *world_ctx,
                          AthenaAnsweredStats *stats_out) {
    if (stats_out) memset(stats_out, 0, sizeof *stats_out);
    if (!a || !prompts || !prompt_lens || !n_prompts || !max_reply || !a->h.n || !world) return;
    if (!k_candidates) k_candidates = 1;
    athena_unlay(a);
    Simplex *m0 = &a->h.lv[0].m;
    if (!m0->n_ports) return;
    simplex_restore(m0);
    if (a->h.res.enabled) resonance_ensure(&a->h);

    size_t wcap = max_reply;
    if (wcap < ((size_t)1 << (1 + 1 + 1 + 1 + 1 + 1))) wcap = (size_t)1 << (1 + 1 + 1 + 1 + 1 + 1);
    unsigned char *draft = nought(max_reply + 1, sizeof *draft);
    unsigned char *wbuf = nought(wcap + 1, sizeof *wbuf);
    unsigned char **pend_w = nought(n_prompts, sizeof *pend_w);
    size_t *pend_wl = nought(n_prompts, sizeof *pend_wl);
    size_t *pre_q16 = nought(n_prompts, sizeof *pre_q16);
    bool *is_closed = nought(n_prompts, sizeof *is_closed);
    bool *pend_new = nought(n_prompts, sizeof *pend_new);
    ObligationLedger led;
    obligation_ledger_init(&led);

    size_t n_drafts = 0, closed_exact = 0, answered_updates = 0;
    size_t committed = 0, field_steps = 0, gamma_zero = 0, delta_lnz_q16 = 0;
    bool was_asking = a->h.asking;

    /* Batched two-phase rounds: keep holarchy_ask(true) held across the entire draft/world-query
     * pass so hold_index/hold_interfaces/locale_index and 49M-vertex simplex_prune_unheard run
     * O(rounds) times instead of O(n_prompts) times (30x-100x speedup on large checkpoints). */
    for (size_t round = 0; round < k_candidates; round++) {
        size_t n_pend = 0;
        memset(pend_new, 0, n_prompts * sizeof *pend_new);
        holarchy_ask(&a->h, true);
        for (size_t p = 0; p < n_prompts; p++) {
            if (is_closed[p]) continue;
            const unsigned char *pr = prompts[p];
            size_t pl = prompt_lens[p];
            holarchy_reset(&a->h);
            obligation_ledger_reset(&led);
            for (size_t j = 0; j < pl; j++) {
                size_t sy = (size_t)pr[j];
                athena_hear(a, sy);
                obligation_ledger_observe(&led, a, sy, false);
            }
            AthenaReplyStats rs = {0};
            size_t dl = athena_reply_beam(a, draft, max_reply, &led, 1, &rs);
            draft[dl] = 0;
            n_drafts++;
            field_steps += dl;

            size_t wlen = 0;
            bool closed = false;
            (void)world(world_ctx, pr, pl, draft, dl, wbuf, wcap, &wlen, &closed);
            if (closed) {
                closed_exact++;
                gamma_zero++;
                is_closed[p] = true;
                if (!a->st.reading) (void)athena_verified_record(a, pr, pl, draft, dl);
                continue;
            }
            if (wlen && !a->st.reading) {
                if (wlen > wcap) wlen = wcap;
                wbuf[wlen] = 0;
                bool dup_w = (pend_wl[p] == wlen && pend_w[p] && !memcmp(pend_w[p], wbuf, wlen));
                if (dup_w) {
                    is_closed[p] = true; /* stationary world consequence already deposited */
                    continue;
                }
                free(pend_w[p]);
                pend_w[p] = nought(wlen + 1, sizeof *pend_w[p]);
                memcpy(pend_w[p], wbuf, wlen);
                pend_wl[p] = wlen;
                pre_q16[p] = measure_answer_surprise_q16(a, pr, pl, wbuf, wlen);
                pend_new[p] = true;
                n_pend++;
            }
        }
        if (!n_pend) break;

        /* Phase 2: single atomic world-return deposit pass under holarchy_ask(false). */
        holarchy_ask(&a->h, false);
        for (size_t p = 0; p < n_prompts; p++) {
            if (!pend_new[p] || !pend_wl[p] || !pend_w[p]) continue;
            const unsigned char *pr = prompts[p];
            size_t pl = prompt_lens[p];
            holarchy_reset(&a->h);
            for (size_t j = 0; j < pl; j++) athena_hear(a, (size_t)pr[j]);
            for (size_t j = 0; j < pend_wl[p]; j++) athena_hear(a, (size_t)pend_w[p][j]);
            holarchy_close(&a->h);
            committed += pl + pend_wl[p];
            size_t before_n = a->n_verified;
            if (athena_verified_record(a, pr, pl, pend_w[p], pend_wl[p]) && a->n_verified > before_n &&
                a->verified_consolidated == before_n)
                a->verified_consolidated = a->n_verified;
            answered_updates++;
        }

        /* Phase 3: single read-only post-deposit surprise check (delta_lnz_q16). */
        holarchy_ask(&a->h, true);
        for (size_t p = 0; p < n_prompts; p++) {
            if (!pend_new[p] || !pend_wl[p] || !pend_w[p]) continue;
            size_t post_q16 = measure_answer_surprise_q16(a, prompts[p], prompt_lens[p], pend_w[p], pend_wl[p]);
            if (pre_q16[p] > post_q16) delta_lnz_q16 += pre_q16[p] - post_q16;
        }
    }
    holarchy_ask(&a->h, was_asking);
    if (reweigh && !a->st.reading && (committed || a->verified_consolidated < a->n_verified))
        athena_weigh(a);

    if (stats_out) {
        stats_out->prompts = n_prompts;
        stats_out->drafts = n_drafts;
        stats_out->closed_exact = closed_exact;
        stats_out->answered_updates = answered_updates;
        stats_out->committed_syms = committed;
        stats_out->field_steps = field_steps;
        stats_out->gamma_zero_halts = gamma_zero;
        stats_out->delta_lnz_q16 = delta_lnz_q16;
    }
    for (size_t p = 0; p < n_prompts; p++) free(pend_w[p]);
    free(pend_w), free(pend_wl), free(pre_q16), free(is_closed), free(pend_new);
    obligation_ledger_free(&led);
    free(wbuf), free(draft);
}
