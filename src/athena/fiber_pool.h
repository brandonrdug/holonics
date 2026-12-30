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

/* Epoch 3.4: Warrant-guarded CondensedChord carrier (SparseChordTower.lean).
 * Locks low-surprise laminar interiors to suppress host organ wakeups while enforcing:
 *   1. Cumulative warrant drift bound: drift_q16 < (hold_places(ticks + 1) << 1) << HOLD_FRACTION,
 *   2. Boundary wake guard (never skip cut0 separators or rest bytes),
 *   3. Dark-information / I3 < 0 wake guard (never skip binary_skip or open Registers crossing). */
typedef struct {
    size_t run_len;        /* consecutive low-surprise matches */
    size_t ticks;          /* ticks since last wake/reset */
    size_t drift_q16;      /* cumulative Q16 warrant drift */
    size_t lock_hits;      /* total chord_skip ticks */
    size_t drift_wakes;    /* locks broken by surprise or warrant drift */
    size_t dark_wakes;     /* locks broken/suppressed by dark/binary_skip or open crossing */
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

typedef bool (*AthenaPlayJudge)(const void *ctx, const unsigned char *prompt, size_t n_prompt,
                                const unsigned char *reply, size_t n_reply);

typedef struct {
    size_t prompts, accepted, rejected, committed;
} AthenaPlayStats;

/* Stage 37: Per-fiber multi-clause obligation cavity stack & learned modality-agnostic BoundaryFace. */
typedef struct {
    size_t open_op;     /* learned opening operator unit (L0) */
    size_t close_op;    /* expected closing operator unit (L0) */
    size_t close_rest;  /* expected closing boundary rest unit (NONE: any learned rest) */
    size_t ent_a;       /* first participant unit (e.g. actor) */
    size_t ent_b;       /* second participant unit (e.g. partner) */
    bool resolved;      /* true once discharged by matching closing clause + rest */
} RelObligation;

typedef struct {
    RelObligation *rel;
    size_t n_rel, rel_cap;
    size_t rel_open;          /* unresolved relational obligations */
    bool rel_cue_b;           /* learned cue convention: true = ent_b first, false = ent_a first */
    bool rel_cue_known;       /* true once observed from prompt or prior discharged clause */
    size_t delim_depth;       /* unclosed paired delimiter depth from Counters */
    size_t prompt_delim_depth;/* Counters delimiter depth open at the end of the prompt */
    size_t live_open_depth;   /* unclosed paired frame depth from live_boundary_face */
    size_t live_expected_close;
    bool live_silence_wins;
    bool live_boundary_closed;
    bool step_open;           /* active Steps calculation awaiting its learned rest */
    size_t step_rest;         /* learned Steps rest symbol for active calculation */
    bool sensory_open;        /* active Rings/Membrane sensory turn awaiting completion */
    size_t opened;            /* total obligations opened across prompt + reply */
    size_t discharged;        /* total obligations discharged during reply */
    size_t content_units;     /* non-rest/non-idle units closed during reply */
    size_t reply_syms;        /* symbols emitted since reply began */
    size_t last_ep_len;       /* synced r->ep_len cursor */
    bool just_closed_delim;
    bool just_discharged_step;
    bool just_discharged_rel;
} ObligationLedger;

typedef struct {
    size_t emitted;
    size_t opened;
    size_t discharged;
    size_t rel_open;
    size_t delim_depth;
    size_t forks;
    bool stopped_by_face;
} AthenaReplyStats;

typedef struct {
    size_t prompts, candidates, proposal_sets;
    size_t accepted, rejected, expired, committed_syms;
    size_t stopped_by_face, field_steps;
} AthenaHolarchyPlayStats;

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

/* Stage 37: Per-fiber ObligationLedger & modality-agnostic learned BoundaryFace stop gate. */
void obligation_ledger_init(ObligationLedger *led);
void obligation_ledger_reset(ObligationLedger *led);
void obligation_ledger_free(ObligationLedger *led);
bool athena_is_learned_rest(const struct Athena *a, size_t sym);
void obligation_ledger_observe(ObligationLedger *led, const struct Athena *a, size_t sym, bool in_reply);
bool obligation_ledger_apply_cue(const ObligationLedger *led, const struct Athena *a, size_t *drive, size_t np);
bool athena_boundary_face_stop(const struct Athena *a, const ObligationLedger *led, size_t last_sym,
                               const size_t *next_drive, size_t np);

/* Stage 37/40: Unified reply generator governed by ObligationLedger + learned BoundaryFace,
 * with Stage 40 susceptibility-triggered (L12) incremental multi-fiber trajectory selection (k_beam > 1). */
size_t athena_reply_beam(struct Athena *a, unsigned char *out, size_t cap,
                         ObligationLedger *led, size_t k_beam, AthenaReplyStats *stats_out);
size_t athena_reply(struct Athena *a, unsigned char *out, size_t cap,
                    ObligationLedger *led, AthenaReplyStats *stats_out);

/* Stage 37: Full-Holarchy closed-loop GPU/CPU Field + field.card.c + FieldProposalSet + PROV_EXTERNAL
 * online agency loop (ext_drive from L0..Lk + Resonance + Registers + Steps + Counters + UnitAge + Membrane,
 * ObligationLedger + BoundaryFace stop gate, canonical field_commit_with onto full Athena). */
void athena_play_holarchy(struct Athena *a, const unsigned char *const *prompts, const size_t *prompt_lens,
                          size_t n_prompts, size_t k_candidates, size_t max_reply, bool reweigh,
                          AthenaPlayJudge judge, const void *judge_ctx, AthenaHolarchyPlayStats *stats_out);

/* Stage 37: Live sparse GPU/CPU field.card.c free rollout on Athena's higher-level unit Simplex (lv[1].m). */
size_t athena_play_sparse_upper(struct Athena *a, size_t n_fibers, size_t steps, size_t *out_units);

/* Epoch 2 (L30_PLAY_ANSWERED_ACT: AnsweredAct.lean + HolonicWorldReturnDeposit.lean):
 * Concrete world-consequence channel w = W(d). Given prompt and draft reply d, writes the concrete
 * world consequence w into world_out[0..world_cap), setting *world_len and *closed_out (true iff
 * reflection Gamma = 0). Deposits paired (d, w) evidence with zero self-credit and zero discarded misses. */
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
