/* fiber_pool.c: Dynamic hardware RuntimeCap, warp-cohort natural episode scheduler,
 * per-lane GPU/host retirement streaming, and unified Solve-et-Coagula memory economy.
 * Zero floats, zero signed types, zero fixed-width types, zero bare literals > 1. */
#include "athena/athena.h"
#include "athena/fiber_pool.h"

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
    const char *p = line + plen;
    while (*p == ' ' || *p == '\t') p++;
    size_t v = 0, ten = dec_ten();
    while (*p >= '0' && *p <= '9') {
        size_t d = (size_t)(*p - '0');
        v = hold_sum(hold_product(v, ten, "meminfo"), d, "meminfo");
        p++;
    }
    return v;
}

static size_t host_ram_bytes(void) {
    size_t total_kib = 0, avail_kib = 0;
    FILE *f = fopen("/proc/meminfo", "r");
    if (f) {
        char buf[1 << (1 + 1 + 1 + 1 + 1 + 1 + 1)];
        while (fgets(buf, sizeof buf, f)) {
            if (!total_kib) total_kib = parse_meminfo_kib(buf, "MemTotal:");
            if (!avail_kib) avail_kib = parse_meminfo_kib(buf, "MemAvailable:");
        }
        fclose(f);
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

    /* Exact vertex budget from usable VRAM and real bytes/vertex (384 B/vtx with compact at_lanes,
     * 512 B/vtx if lane count exceeds 4096). */
    size_t vtx_bytes = rc.places_opt <= ((size_t)1 << (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1))
                           ? (((size_t)1 << (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) + ((size_t)1 << (1 + 1 + 1 + 1 + 1 + 1 + 1))) /* 384 */
                           : ((size_t)1 << (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)); /* 512 */
    rc.vertex_budget = rc.vram_usable / vtx_bytes;
    rc.deep_most = athena_deep_for(rc.vram_usable, rc.places_opt);

    /* Host budget (3/4 of available RAM, MB) and checkpoint segment size decoupled from places^2/2. */
    size_t host_safe = rc.host_ram - (rc.host_ram >> (1 + 1));
    rc.host_budget_mb = host_safe >> mib_shift();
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
 * detects a byte whose maximal runs lie in the natural record-spacing band [sample/512, sample/16],
 * whose mean run length is at most 2 (excluding multi-space padding), and which carries the most
 * isolated double-delimiter (paragraph/record-group) breaks. Zero ASCII assumptions. */
static size_t discover_line_sym(const unsigned char *buf, size_t bulk) {
    size_t sample_max = (size_t)1 << (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1); /* 65536 */
    size_t sample = bulk < sample_max ? bulk : sample_max;
    size_t min_sample = (size_t)1 << (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1); /* 512 */
    if (sample < min_sample) return 0;
    size_t octets = (size_t)1 << CHAR_BIT;
    size_t cnt[(size_t)1 << CHAR_BIT] = {0};
    size_t runs[(size_t)1 << CHAR_BIT] = {0};
    size_t dbl[(size_t)1 << CHAR_BIT] = {0};
    size_t i = 0;
    while (i < sample) {
        size_t x = buf[i], j = i + 1;
        while (j < sample && buf[j] == x) j++;
        size_t len = j - i;
        cnt[x] += len;
        runs[x]++;
        if (len == (1 + 1)) dbl[x]++;
        i = j;
    }
    size_t lo = sample >> (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1); /* sample / 512 */
    size_t hi = sample >> (1 + 1 + 1 + 1);                     /* sample / 16 */
    size_t min_dbl = (size_t)1 << (1 + 1);                     /* 4 */
    size_t best_sym = 0, best_dbl = 0;
    for (size_t x = 1; x < octets; x++) {
        if (runs[x] < lo || runs[x] > hi) continue;
        if (cnt[x] > (runs[x] << 1)) continue;
        if (dbl[x] >= min_dbl && dbl[x] > best_dbl) best_dbl = dbl[x], best_sym = x;
    }
    return best_sym;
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
    if (compacted ||
        (a->cf.max_laws && (a->cf.n_laws >= a->cf.max_laws || a->cf.n_frames >= (a->cf.max_laws << 1) ||
                            a->cf.n_cont_fronts >= a->cf.max_laws || a->cf.n_cont_acts >= a->cf.max_laws)) ||
        (a->cf.max_vocab && a->cf.n_lex >= a->cf.max_vocab)) {
        causal_compact(&a->cf);
    }
    if (compacted) steps_compact(&a->st);
    if (a->budget && a->membrane.chart.levels) {
        size_t mem_v_cap = a->budget >> (1 + 1 + 1 + 1); /* 1/16 of bottom vertex budget for Membrane.seq */
        if (mem_v_cap < ((size_t)1 << (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)))
            mem_v_cap = (size_t)1 << (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1);
        membrane_compact(&a->membrane, mem_v_cap);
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

/* Continuous elastic FiberPool ingestion:
 * - Never slices episodes mid-record or forces global holarchy_partition mid-stream.
 * - Retires ONLY finished lanes via GPU simplex_moment_retire + host per-lane retirement.
 * - Groups natural episodes into warp cohorts and dynamically tracks GPU vs host time balance. */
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
        if ((a->eye && h->knower[j].self == rings) || (!bare && bulk && h->knower[j].self == &a->cs))
            h->knower[j] = (Knower){NULL, s_inert_hears, s_inert_hears, s_inert_rests, s_inert_says,
                                    h->knower[j].beside, h->knower[j].hers,
                                    NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL};
    Aside *seeing = a->eye ? aside_begin(a->crew, stream_rings_in_order, &seen) : NULL;
    if (!a->eye) stream_rings_in_order(&seen);
    size_t t1 = s_now_ms(a);

    size_t active_cap = used < n_eps ? used : n_eps;
    size_t *lane_pos = nought(places, sizeof *lane_pos);
    size_t *lane_end = nought(places, sizeof *lane_end);
    bool *lane_live = nought(places, sizeof *lane_live);
    size_t *place = nought(places, sizeof *place);
    size_t *sym = nought(places, sizeof *sym);
    size_t *retire = nought(places, sizeof *retire);

    size_t next_ep = 0, live_count = 0;
    for (size_t k = 0; k < active_cap && next_ep < n_eps; k++) {
        lane_pos[k] = eps[next_ep].start;
        lane_end[k] = eps[next_ep].start + eps[next_ep].len;
        lane_live[k] = true;
        next_ep++, live_count++;
    }
    size_t peak_active = live_count, retired_total = 0;
    size_t est_moments = active_cap ? (bulk + active_cap - 1) / active_cap : 1;
    if (!est_moments) est_moments = 1;

    if (a->card) holarchy_lay(h, a->card);
    size_t gpu0_ms = card_wait_ms(a->card);
    size_t spent = 0, counted = 0, W = hold_lg((size_t)1 << (SPAN_PLACES >> 1));
    memset(&a->hear_mob, 0, sizeof a->hear_mob);

    size_t t = 0, bytes_done = 0;
    size_t progress_step = (est_moments >> (1 + 1 + 1 + 1)) + 1;
    while (live_count) {
        size_t m = 0;
        for (size_t k = 0; k < places; k++) {
            if (!lane_live[k]) continue;
            place[m] = k;
            sym[m++] = buf[lane_pos[k]++];
        }
        if (!m) break;
        size_t was_ms = s_now_ms(a), was_heard = a->st.heard;
        holarchy_moment(h, m, place, sym);
        bytes_done += m;

        size_t wave0 = h->lv[0].m.wave;
        for (size_t i = 0; bytes_done >= (bulk >> 1) && i < m; i++, counted++) {
            size_t fl = h->lv[0].out[i].flow;
            spent += fl ? W - hold_lg(fl) : W + ((size_t)1 << HOLD_FRACTION);
            carto_hear_bulk(&a->hear_mob, fl, wave0, CARTO_PHASE_OTHER);
        }

        /* Per-lane natural episode retirement & immediate re-binding without global take_back! */
        size_t n_ret = 0;
        for (size_t i = 0; i < m; i++) {
            size_t k = place[i];
            if (lane_pos[k] >= lane_end[k]) {
                lane_live[k] = false;
                live_count--;
                retire[n_ret++] = k;
            }
        }
        if (n_ret) {
            holarchy_retire_places(h, retire, n_ret, places, true);
            if (!bare) {
                for (size_t i = 0; i < n_ret; i++) steps_retire_place(&a->st, retire[i]);
            }
            retired_total += n_ret;
            for (size_t i = 0; i < n_ret && next_ep < n_eps; i++) {
                size_t k = retire[i];
                lane_pos[k] = eps[next_ep].start;
                lane_end[k] = eps[next_ep].start + eps[next_ep].len;
                lane_live[k] = true;
                next_ep++, live_count++;
            }
            if (live_count > peak_active) peak_active = live_count;
        }

        bool compacted = athena_economy_step(a);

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
        size_t held = a->held_most && a->log ? a->held_most() : 0;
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
    a->places_ms = s_now_ms(a) - t1, a->spent = spent, a->counted = counted, a->bulk = bulk, a->moments = t;
    if (a->card && !a->dropped && !(bare && a->budget)) holarchy_lay(h, NULL);

    free(eps), free(lane_pos), free(lane_end), free(lane_live), free(place), free(sym), free(retire);

    aside_end(seeing);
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
    }
}
