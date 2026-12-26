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

typedef struct {
    size_t episodes, retired_lanes, peak_active, final_active;
    size_t gpu_ms, host_ms;
} FiberPoolStats;

typedef struct {
    size_t episodes, rounds, total_visits, min_visits, max_visits;
    size_t total_gain_q16, bytes_heard;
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
