/* complex.h: Adaptive Port-Coupled Transport Complex (docs/COMPLETE_ARCHITECTURE.md, docs/NETWORK.md module `complex`).
 *
 * One unified physical mechanism for listening, writing and learning:
 *  - Dynamic boundary ports (born on demand as unseen symbols/receptors arrive; no fixed alphabet size).
 *  - Dual-clock coprime ring bank (arrival-clocked micro-phase + defect-peak-clocked coarse phase, via src/group).
 *  - Three-timescale sparse transport cells and bilateral oriented contacts (Bipole pairs, zero privileged sign):
 *      Fast:   bipolar wave scatter, symmetric threshold coincidence, Kirchhoff water-filling equilibrium at boundary.
 *      Medium: fast-relaxing Physarum associative conductance (M), recurrent Scale-1 context traces, Krohn-Rhodes reset
 *              latches, and local cellular refractory adaptation.
 *      Slow:   structural conductance (W) updated by zero-tape reciprocal return waves with carried remainders,
 *              defect-driven births (zero randomness), frustration-driven fission, and conserved upward leak.
 *  - Two surfaces: GPU kernels in complex.card.c run parallel wave scatter and reciprocal return across active contacts
 *    (compiled to NVPTX sm_89 and runnable via card=here); CPU cores own sparse morphogenesis, Kirchhoff equilibrium,
 *    ring clocks, and bit-packed checkpointing via src/store.
 */
#ifndef COMPLEX_H
#define COMPLEX_H

#include "card/card.h"
#include "cores/cores.h"
#include "group/group.h"
#include "number/number.h"
#include "store/store.h"

#include <stdbool.h>

/* Contact endpoint channel kinds (all unsigned, no signed flags). */
enum {
    CHAN_PORT,        /* boundary port (direct lag tap) */
    CHAN_RING,        /* arrival-clocked coprime ring phase place */
    CHAN_COARSE,      /* defect-clocked coarse ring phase place */
    CHAN_CELL,        /* interior conjunctive / recurrent / latch cell */
    CHAN_KINDS
};

/* Cell scale roles. */
enum {
    SCALE_LAG,        /* direct lag-tap boundary anchor */
    SCALE_RING,       /* arrival-clocked ring phase cell */
    SCALE_CONJ,       /* defect-born conjunctive junction (multi-lag, skip-lag, CRT intersection, cross-scale) */
    SCALE_COARSE,     /* Scale-1 defect-clocked motif / recurrent context cell */
    SCALE_LATCH,      /* Krohn-Rhodes internal resettable latch cell */
    SCALE_KINDS
};

/* Kernel operand bundle shared by complex.c and complex.card.c (both host and NVPTX).
 * Every array pointer is passed as a device/host address (`size_t` on 64-bit host and nvptx64). */
typedef struct {
    size_t out_off, out_len;                 /* per-cell outgoing edge slice [off, off + len) */
    size_t edge_dst;                         /* destination port index per edge */
    size_t edge_w_fore, edge_w_back;         /* slow structural conductance W (Bipole SoA) */
    size_t edge_r_fore, edge_r_back;         /* carried work remainder for W */
    size_t edge_m_fore, edge_m_back;         /* fast Physarum associative conductance M */
    size_t edge_lr_fore, edge_lr_back;       /* carried leak remainder for M */
    size_t active_cell, active_wave, active_fast; /* active cells, firing amplitude (0..U), fast_plastic flag (0/1) */
    size_t drive_fore, drive_back;           /* per-port accumulated forward wave drive [n_active * n_ports] or [n_ports] */
    size_t defect_fore, defect_back;         /* per-port conserved boundary defect [n_ports] */
    size_t cell_ret_fore, cell_ret_back;     /* per-active-cell net reciprocal return wave */
    size_t cell_frust;                       /* per-active-cell cancelled opposing return mass */
    size_t n_active, n_ports;
    size_t port_flow;                        /* conserved boundary capacity U */
    size_t work_div;                         /* carried-remainder step denominator = base_work_div * n_active */
    size_t w_cap, m_cap;                     /* conductance saturation caps */
    size_t fast_gain, fast_leak_den;         /* Physarum dilation quantum and conserved leak denominator */
    size_t target_port;                      /* boundary event port y (NONE if no dilation) */
    size_t learn_slow, learn_fast;           /* booleans as 0/1: update W (listening), update M (listening & writing) */
} ComplexOps;

#ifndef __NVPTX__

/* Caller-supplied scale configuration (zero hidden magic literals inside src/complex). */
typedef struct {
    size_t port_flow;            /* conserved total port flow U (e.g. 1024) */
    size_t lag_depth;            /* boundary waveguide delay depth (e.g. 6) */
    size_t work_div;             /* slow reciprocal step divisor per active cell (e.g. 4) */
    size_t w_cap;                /* maximum structural conductance magnitude (e.g. 8192) */
    size_t m_cap;                /* maximum fast Physarum conductance magnitude (e.g. 2048) */
    size_t fast_gain;            /* fast Physarum dilation step on co-activation (e.g. 64) */
    size_t fast_leak_den;        /* conserved leak denominator for M (e.g. 32) */
    size_t trace_leak_den;       /* conserved leak denominator for Scale-1 traces (e.g. 16) */
    size_t birth_defect;         /* minimum boundary defect to trigger defect-driven birth (e.g. 512) */
    size_t fission_thresh;       /* cumulative cancelled frustration threshold for fission (e.g. 4096) */
    size_t max_cells;            /* bounded body cell budget (0 = unbounded growth) */
    size_t fatigue_div;          /* cellular refractory adaptation denominator (0 = off) */
    size_t latch_count;          /* number of Krohn-Rhodes internal reset latches (e.g. 8) */
    const size_t *arrival_dims;  /* coprime arrival-ring lengths */
    size_t n_arrival_rings;
    const size_t *coarse_dims;   /* coprime defect-clocked ring lengths */
    size_t n_coarse_rings;
} ComplexCfg;

/* Sparse receptive cone input for a conjunctive cell (addressed by topological incidence, never hashed). */
typedef struct {
    size_t kind;                 /* CHAN_PORT (lag tap), CHAN_RING, CHAN_COARSE, CHAN_CELL */
    size_t slot;                 /* lag index, ring index, or cell index */
    size_t val;                  /* expected port/phase value (or orientation) */
    Bipole weight;               /* learnable incoming weight (updated by reciprocal return) */
    Bipole rem;                  /* carried work remainder */
} ConeIn;

/* Incidence trie node (pure place-addressed linked adjacency, never hashed) for O(cone_len) active-cell lookup. */
typedef struct {
    size_t key_a, key_b;         /* (tap/channel id, value) */
    size_t child, sibling;       /* first child, next sibling (NONE if none) */
    size_t cell;                 /* conjunctive cell anchored at this exact cone (NONE if internal only) */
} ConeNode;

/* Interior transport cell metadata (host morphogenesis + fast/medium state). */
typedef struct {
    size_t scale;                /* SCALE_* */
    size_t parent;               /* coarser parent cell for conserved upward leak (NONE if root) */
    size_t coarse_cell;          /* paired Scale-1 coarse motif cell (NONE if not yet born) */
    size_t sub_root;             /* dedicated ConeNode root anchored at this cell (O(1) place addressing, zero hash!) */
    size_t in_off, in_len;       /* slice in `cone_in[]` */
    size_t out_off, out_len, out_cap; /* slice in bilateral edge pools */
    size_t theta;                /* symmetric membrane coincidence threshold */
    size_t resource;             /* cellular refractory supply (0..U) */
    size_t resource_rem;         /* carried recovery remainder */
    size_t active_hits;          /* lifetime activation count */
    size_t frustration;          /* cumulative cancelled opposing return mass */
    size_t last_step;            /* step index when cell last fired */
    size_t gain;                 /* learned resonant excitability (floor..U), modulated by reciprocal return */
    Bipole gain_rem;             /* carried remainder for excitability adaptation */
    bool fast_plastic;           /* whether outgoing contacts carry active Physarum M dilation */
    Bipole wave, prev, trace, trace_rem;
    Bipole latch;                /* Krohn-Rhodes resettable internal state */
} Cell;

/* Runtime diagnostics returned per step (all exact unsigned counts). */
typedef struct {
    size_t steps;                /* total steps run */
    size_t heard;                /* world-driven steps */
    size_t written;              /* boundary-free emitted steps */
    size_t hits;                 /* world-driven steps where argmax flow matched world symbol */
    size_t captured_flow;        /* sum of flow[y] landed on true world symbol (exact calibration) */
    size_t defect_peaks;         /* emergent coarse unit boundaries (defect > running mean) */
    size_t births;               /* defect-driven conjunctive cell births */
    size_t fissions;             /* frustration-driven cell fissions */
    size_t fusions;              /* future-aligned cell fusions */
    size_t pruned;               /* cells recycled under bounded body */
} ComplexStats;

typedef struct {
    ComplexCfg cfg;
    size_t *arrival_dims, *coarse_dims;

    /* Dynamic boundary ports (symbol <-> port id, no fixed 256). */
    size_t *port_sym;            /* external symbol code of each born port */
    size_t *port_race;           /* carried-remainder writing race accumulator per port */
    size_t *port_count;          /* hearing count per port */
    size_t *port_root;           /* O(1) ConeNode root anchored at (CHAN_PORT, 0, p) */
    size_t n_ports, port_cap;
    size_t *lag_port;            /* circular waveguide delay taps [lag_depth] (NONE if empty) */
    size_t lag_filled;
    size_t *active_coarse;       /* sparse list of currently suprathreshold Scale-1 coarse cells */
    size_t n_active_coarse, active_coarse_cap;

    /* Dual-clock coprime ring banks (src/group). */
    Torus arrival_torus;
    Torus coarse_torus;
    size_t *ring_cell_base;      /* first cell index per arrival ring */
    size_t *coarse_cell_base;    /* first cell index per coarse ring */
    size_t latch_cell_base;      /* first Krohn-Rhodes latch cell index */
    size_t root_cell;            /* always-active resting baseline cell (learned unigram potential) */
    size_t coarse_unit_base;     /* first Scale-1 coarse recurrent cell index */
    size_t n_coarse_units;

    /* Running local mean boundary defect (carried remainder, detects emergent unit boundaries). */
    size_t defect_ema, defect_ema_rem;

    /* Interior cells & topological incidence graph. */
    Cell *cell;
    size_t n_cells, cell_cap;
    ConeIn *cone_in;
    size_t n_cone_in, cone_in_cap;
    ConeNode *cone_node;
    size_t n_cone_node, cone_node_cap;
    size_t cone_root;

    /* Bilateral outgoing contact pools (SoA for host + GPU parity). */
    size_t *out_off, *out_len;
    size_t *edge_dst;
    size_t *edge_w_fore, *edge_w_back;
    size_t *edge_r_fore, *edge_r_back;
    size_t *edge_m_fore, *edge_m_back;
    size_t *edge_lr_fore, *edge_lr_back;
    size_t n_edges, edge_cap;

    /* Per-step scratch buffers (reused across steps, zero per-step allocation). */
    size_t *active_cell, *active_wave, *active_fast;
    size_t n_active, active_cap;
    Bipole *drive;
    size_t *flow;
    Bipole *defect;
    size_t *ret_fore, *ret_back, *ret_frust;
    size_t scratch_ports, scratch_active;

    /* Two-surface hardware handles (CPU crew + GPU card). */
    Crew *crew;
    Card *card;
    size_t d_out_off, d_out_len, d_edge_dst;
    size_t d_w_fore, d_w_back, d_r_fore, d_r_back;
    size_t d_m_fore, d_m_back, d_lr_fore, d_lr_back;
    size_t d_active_cell, d_active_wave, d_active_fast;
    size_t d_drive_fore, d_drive_back;
    size_t d_defect_fore, d_defect_back;
    size_t d_ret_fore, d_ret_back, d_ret_frust;
    size_t d_cell_cap, d_edge_cap, d_active_cap, d_port_cap;
    bool card_dirty;             /* host morphogenesis added/moved edges needing sync to card */

    /* Last step outcomes (readable by caller). */
    size_t last_predicted_port;
    size_t last_emitted_sym;
    size_t last_defect;
    ComplexStats stats;
} Complex;

extern const CardLane complex_lanes[];

void complex_init(Complex *c, const ComplexCfg *cfg, Crew *crew, Card *card);
void complex_free(Complex *c);

/* The ONE unified step:
 *  - If `world_sym != NONE`: listening — world drives port for `world_sym`, conserved defect reflects back, slow W +
 *    fast M + morphogenesis update. Returns predicted port's symbol (or NONE on very first symbol).
 *  - If `world_sym == NONE`: writing — boundary is free; carried-remainder race fires the next port, fast M and
 *    recurrent/ring/refractory dynamics evolve identically with zero external defect. Returns emitted symbol. */
size_t complex_step(Complex *c, size_t world_sym);

/* Convenience thin wrappers over the exact same `complex_step` (no separate logic!). */
static inline size_t complex_hear(Complex *c, size_t sym) { return complex_step(c, sym); }
static inline size_t complex_write(Complex *c) { return complex_step(c, NONE); }

/* Reset only fast/medium episodic state (keeps slow crystallized W and topology — e.g. for independent prompt reads). */
void complex_reset_medium(Complex *c);

/* Reflect arrival rings (dihedral time-reversal of the phase clock, zero sign). */
void complex_reflect_rings(Complex *c);

/* Bit-packed lossless checkpointing via src/store. */
size_t complex_store(Complex *c, const char *path);
size_t complex_load(Complex *c, const char *path, Crew *crew, Card *card);

#endif
#endif
