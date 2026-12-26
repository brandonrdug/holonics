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

/* Query live GPU SMs, VRAM headroom, CPU cores, and host RAM to derive elastic runtime bounds. */
RuntimeCap athena_runtime_cap(Card *card, Crew *crew);

/* Compute maximum active context depth from usable VRAM and live lane count. */
size_t athena_deep_for(size_t vram_usable, size_t places);

/* Index natural unbroken episodes (paragraph -> line -> unbroken span) grouped into warp cohorts. */
FiberEpisodeSpan *fiber_pool_index(const unsigned char *buf, size_t bulk, size_t line_sym,
                                   size_t target_len, size_t warp_size, size_t *n_out);

/* Unified cross-organ Solve-et-Coagula compaction step across Holarchy, CausalFaces, Steps, Membrane. */
bool athena_economy_step(struct Athena *a);

/* Stream unbroken natural episodes across elastic lanes with per-lane GPU/host retirement and zero global stall. */
void athena_hear_stream(struct Athena *a, const unsigned char *buf, size_t bulk, FiberPoolStats *stats_out);

#endif
