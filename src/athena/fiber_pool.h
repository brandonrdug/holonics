/* fiber_pool.h: Dynamic hardware RuntimeCap, warp-cohort natural episode scheduler,
 * continuous per-lane retirement streaming (zero global shard chopping), and global
 * Solve-et-Coagula memory economy for Athena (Stage 20). */
#ifndef ATHENA_FIBER_POOL_H
#define ATHENA_FIBER_POOL_H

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
} FiberEpisodeSpan;

/* Stage 36: Fixed 64 B/place stationary-contour carrier (zero floats, zero magic dials).
 * Locks predictable laminar fixed-point or period-2 contours to suppress redundant face/vertex
 * churn while symmetrically detecting both unexpected onset and unexpected early absence. */
typedef struct {
    size_t anchor_sym;    /* repeating symbol (or cycle anchor) of the active contour */
    size_t expected_sym;  /* predicted next symbol */
    size_t period;        /* 0 = fixed-point, 2 = alternating cycle */
    size_t run_len;       /* consecutive laminar matches on the active contour */
    size_t mean_run;      /* integer EWMA-by-shift run expectation from prior closed runs */
    size_t var_mad;       /* integer mean absolute deviation of closed run lengths */
    size_t carrier_hits;  /* total bypassed laminar hits (separate from structural V_N) */
    size_t transitions;   /* closed contour runs (self-calibrating shift = hold_places(transitions + 1)) */
} ContourCarrier;

typedef struct {
    size_t episodes, retired_lanes, peak_active, final_active;
    size_t gpu_ms, host_ms, lay_ms;
    size_t contour_skips, absence_breaks, adaptive_save_pm;
} FiberPoolStats;

typedef struct {
    size_t episodes, rounds, total_visits, min_visits, max_visits;
    size_t total_gain_q16, bytes_heard;
    size_t adapt_cost_q16, lockstep_cost_q16;
    size_t *visits; /* optional caller-freed per-episode visit counts if requested */
} FiberEcologyStats;

typedef bool (*AthenaPlayJudge)(const void *ctx, const unsigned char *prompt, size_t n_prompt,
                                const unsigned char *reply, size_t n_reply);

typedef struct {
    size_t prompts, accepted, rejected, committed;
} AthenaPlayStats;

/* Query live GPU SMs, VRAM headroom, CPU cores, and host RAM to derive elastic runtime bounds. */
RuntimeCap athena_runtime_cap(Card *card, Crew *crew);

/* Compute maximum active context depth from usable VRAM and live lane count. */
size_t athena_deep_for(size_t vram_usable, size_t places);

/* Deterministic golden-ratio coprime stride for zero-RNG episode interleaving. */
size_t fiber_fib_coprime(size_t n);

/* Index natural unbroken episodes (paragraph -> line -> unbroken span) grouped into warp cohorts. */
FiberEpisodeSpan *fiber_pool_index(const unsigned char *buf, size_t bulk, size_t line_sym,
                                   size_t target_len, size_t warp_size, size_t *n_out);

/* Unified cross-organ Solve-et-Coagula compaction step across Holarchy, CausalFaces, Steps, Membrane. */
bool athena_economy_step(struct Athena *a);

/* Stage 36: Advance a per-place ContourCarrier; returns true when locked in a stationary contour,
 * and sets *absence_surprise_out > 0 on unexpected early contour termination (ABSENCE_BREAK). */
bool contour_carrier_step(ContourCarrier *c, size_t sym, bool laminar, size_t *absence_surprise_out);

/* Stage 36 (L21_ADAPTIVE_BANDWIDTH, AdaptiveBandwidthCascade.lean): Exact integer sqrtAllocation
 * r_t* = B * isqrt(I_t) / sum_s isqrt(I_s) and discretization costs J(r_adapt) <= J(r_lockstep). */
void athena_sqrt_allocation(const size_t *I, size_t n, size_t B, size_t *r_out,
                            size_t *adapt_cost_q16, size_t *lockstep_cost_q16);

/* Stream unbroken natural episodes across elastic lanes with per-lane GPU/host retirement and zero global stall. */
void athena_hear_stream(struct Athena *a, const unsigned char *buf, size_t bulk, FiberPoolStats *stats_out);

/* Exact integer friction-plasticity active episode ecology (golden-stride + Bresenham/sigma-delta herding,
 * non-zero floor, plasticity-yield weighting that distinguishes learnable structure from incompressible noise). */
void athena_hear_ecology(struct Athena *a, const unsigned char *buf, size_t bulk,
                         size_t rounds, size_t target_len, bool keep_visits, FiberEcologyStats *stats_out);

/* Closed-loop live PROPOSE + external-judge field_seal + field_commit_laid directly on GPU-resident
 * Laid Simplex (zero teardown, zero take_back, zero self-credit on rejected proposals). */
void athena_play_laid(struct Athena *a, const unsigned char *const *prompts, const size_t *prompt_lens,
                      size_t n_prompts, size_t max_reply, AthenaPlayJudge judge, const void *judge_ctx,
                      AthenaPlayStats *stats_out);

#endif
