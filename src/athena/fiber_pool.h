/* fiber_pool.h: Dynamic hardware RuntimeCap, warp-cohort natural episode scheduler,
 * PortCodec-routed per-lane retirement streaming, CondensedChord carrier, PinStack reply beam,
 * and unified Solve-et-Coagula memory economy for Athena (Holonics v2 Phase 1). */
#ifndef ATHENA_FIBER_POOL_H
#define ATHENA_FIBER_POOL_H

#include "athena/codec.h"
#include "card/card.h"
#include "cores/cores.h"
#include <stdbool.h>
#include <stddef.h>

struct Athena;

/* Hardware-derived runtime envelope (zero hand-set power-of-2 structural dials). */
typedef struct {
    size_t sm_count, warp_size, crew_cores;
    size_t vram_total, vram_spare, vram_usable, host_ram;
    size_t places_min, places_opt, places_max;
    size_t vertex_budget, deep_most, host_budget_mb, segment_bytes;
} RuntimeCap;

typedef struct {
    size_t start, len, bucket;
    CodecKind kind;
} FiberEpisodeSpan;

/* Warrant-guarded CondensedChord carrier (SparseChordTower.lean), with merged run-length
 * absence-break telemetry (replaces retired ContourCarrier). */
typedef struct {
    size_t run_len;        /* consecutive low-surprise matches */
    size_t ticks;          /* ticks since last wake/reset */
    size_t drift_q16;      /* cumulative Q16 warrant drift */
    size_t lock_hits;      /* total chord_skip ticks */
    size_t drift_wakes;    /* locks broken by surprise or warrant drift */
    size_t dark_wakes;     /* locks broken/suppressed by dark/binary_skip or open crossing */
    size_t mean_run;       /* integer EWMA-by-shift run expectation from prior closed runs */
    size_t var_mad;        /* integer mean absolute deviation of closed run lengths */
    size_t transitions;    /* closed chord runs */
    size_t absence_breaks; /* unexpected early chord terminations */
    bool locked;           /* armed for interior chord_skip */
    bool has_prev;         /* previous symbol cached for carto phase (avoids random buf[pos-2]) */
    unsigned char prev_sym;
} CondensedChord;

typedef struct {
    size_t episodes, retired_lanes, peak_active, final_active;
    size_t gpu_ms, host_ms, lay_ms;
    size_t contour_skips, absence_breaks, adaptive_save_pm;
    size_t chord_lock_pm, drift_wakes, dark_wakes;
} FiberPoolStats;

typedef struct {
    size_t episodes, rounds, total_visits, min_visits, max_visits;
    size_t total_gain_q16, bytes_heard;
    size_t adapt_cost_q16, lockstep_cost_q16;
    size_t *visits; /* optional caller-freed per-episode visit counts if requested */
} FiberEcologyStats;

typedef struct {
    size_t emitted;
    size_t opened;
    size_t discharged;
    size_t rel_open;
    size_t delim_depth;
    size_t forks;
    bool stopped_by_face;
} AthenaReplyStats;

/* Query live GPU SMs, VRAM headroom, CPU cores, and host RAM to derive elastic runtime bounds. */
RuntimeCap athena_runtime_cap(Card *card, Crew *crew);

/* Compute maximum active context depth from usable VRAM and live lane count. */
size_t athena_deep_for(size_t vram_usable, size_t places);

/* Deterministic golden-ratio coprime stride for zero-RNG episode interleaving. */
size_t fiber_fib_coprime(size_t n);

/* Index natural unbroken episodes (skipping CODEC_SENSORY when cs != NULL) grouped into warp cohorts. */
FiberEpisodeSpan *fiber_pool_index_codec(const unsigned char *buf, size_t bulk, const PortCodecSpans *cs,
                                         size_t line_sym, size_t target_len, size_t warp_size, size_t *n_out);
FiberEpisodeSpan *fiber_pool_index(const unsigned char *buf, size_t bulk, size_t line_sym,
                                   size_t target_len, size_t warp_size, size_t *n_out);

/* Unified cross-organ Solve-et-Coagula compaction step across Holarchy, Steps, and Membrane. */
bool athena_economy_step(struct Athena *a);

/* Exact integer sqrtAllocation r_t* = B * isqrt(I_t) / sum_s isqrt(I_s). */
void athena_sqrt_allocation(const size_t *I, size_t n, size_t B, size_t *r_out,
                            size_t *adapt_cost_q16, size_t *lockstep_cost_q16);

/* Stream unbroken natural episodes across elastic lanes with PortCodec separation and per-lane retirement. */
void athena_hear_stream(struct Athena *a, const unsigned char *buf, size_t bulk, FiberPoolStats *stats_out);

/* Exact integer friction-plasticity active episode ecology. */
void athena_hear_ecology(struct Athena *a, const unsigned char *buf, size_t bulk,
                         size_t rounds, size_t target_len, bool keep_visits, FiberEcologyStats *stats_out);

/* Learned rest predicate shared by Membrane, segment_end, and PinStack. */
bool athena_is_learned_rest(const struct Athena *a, size_t sym);

/* Unified reply generator governed directly by PinStack + learned BoundaryFace,
 * with susceptibility-triggered multi-fiber trajectory selection (k_beam > 1). */
size_t athena_reply_beam(struct Athena *a, unsigned char *out, size_t cap,
                         size_t k_beam, AthenaReplyStats *stats_out);
size_t athena_reply(struct Athena *a, unsigned char *out, size_t cap,
                    AthenaReplyStats *stats_out);

/* Live sparse GPU/CPU field.card.c free rollout on Athena's higher-level unit Simplex (lv[1].m). */
size_t athena_play_sparse_upper(struct Athena *a, size_t n_fibers, size_t steps, size_t *out_units);

/* Concrete world-consequence channel w = W(d) (AnsweredAct.lean + HolonicWorldReturnDeposit.lean). */
typedef bool (*AthenaWorldReturn)(const void *ctx,
                                  const unsigned char *prompt, size_t n_prompt,
                                  const unsigned char *draft, size_t n_draft,
                                  unsigned char *world_out, size_t world_cap,
                                  size_t *world_len, bool *closed_out);

typedef struct {
    size_t prompts, drafts, closed_exact, answered_updates;
    size_t committed_syms, field_steps, gamma_zero_halts;
    size_t delta_lnz_q16;
} AthenaAnsweredStats;

void athena_play_answered(struct Athena *a,
                          const unsigned char *const *prompts, const size_t *prompt_lens,
                          size_t n_prompts, size_t k_candidates, size_t max_reply,
                          bool reweigh, AthenaWorldReturn world, const void *world_ctx,
                          AthenaAnsweredStats *stats_out);

#endif
