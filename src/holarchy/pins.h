/* pins.h: Domain-General Closed-Mode PinStack (Hodge/DtN + Maxwell-Calladine + L16 Chiral 3-Cycle)
 * and BoundaryDuality-Faithful Multi-Fiber Tension/Mutual-Loss Circulation (Epoch 2).
 *
 * Replaces detached scalar governors (G_authored: rew/pen/dup_imm/bonus) and brittle text-only
 * stop heuristics with:
 *   1. PinStack: closed-mode harmonic pins (open scopes, chiral entity cycles, relational frames,
 *      algebraic/unfolding goals) condensed onto boundary ports via DtN Schur elimination on close
 *      and preserved without open-chain decay across 64-512+ intervening symbols.
 *   2. Context-conditioned rest closure (prevents false stops such as `self.` in Python/C).
 *   3. Multi-fiber tension/mutual-loss circulation (L05 face-current anti-lock, L18 Flock mutual
 *      loss, HolonicWorldReturnDeposit Gamma=0 halt) via opaque callbacks so Track T1 and Track T3
 *      remain cleanly decoupled. Zero floats, zero signed types, zero bare literals > 1. */
#ifndef HOLARCHY_PINS_H
#define HOLARCHY_PINS_H

#include "holarchy/holarchy.h"

struct Athena;
struct PinBody;

typedef struct {
    size_t re_mag, im_mag;
    bool re_neg, im_neg;
} SmithComp;

typedef struct {
    SmithComp gamma;          /* Q16 reflection coeff Gamma = (z - 1) / (z + 1) */
    size_t gamma_sq_q16;      /* |Gamma|^2 in Q16 */
    size_t tpow_q16;          /* 1 - |Gamma|^2 = 4pd / ((p+d)^2 + q^2) in Q16 */
    size_t rho_q16;           /* hyperbolic distance artanh(|Gamma|) in Q16 */
    size_t vswr_q8;           /* (1 + |Gamma|) / (1 - |Gamma|) in Q8 */
    size_t quadrant;          /* exact quadrant 0..3 */
    bool exact_passive;       /* |Gamma|^2 <= 1 (SmithChart.lean gaussian_smith_exact) */
} SmithPoint;

typedef struct {
    SmithPoint cur;
    size_t r_t_q16;           /* resistive impedance ratio r_t >= 0 */
    size_t x_t_mag_q16;       /* reactive obligation debt |x_t| */
    bool x_t_neg;             /* false: inductive (+ pushing), true: capacitive (- closing) */
    size_t path_len_hyp_q16;  /* cumulative hyperbolic path length */
    size_t winding_pos;       /* CCW quarter-turns (winding_z4 = pos - neg) */
    size_t winding_neg;       /* CW quarter-turns */
    size_t spiral_in;         /* contracting steps |Gamma_t|^2 < |Gamma_{t-1}|^2 */
    size_t spiral_out;        /* expanding steps |Gamma_t|^2 > |Gamma_{t-1}|^2 */
    size_t spiral_out_streak; /* consecutive expanding steps */
    size_t halt_dist_q16;     /* |Gamma_t|^2 */
    size_t cross_basin_tpow_pm;
    size_t open_pole_gap_q16; /* 1 - K from 8-angle Pythagorean renewal curve */
    size_t renewal_peak_gamma_q16;
    size_t prev_r_q16;
    size_t prev_quad;
    bool have_prev;
    size_t steps;
} SmithState;

typedef struct {
    size_t lift_w;            /* monotonic progress coordinate (non-returning units) */
    size_t lift_s;            /* cumulative step coordinate */
    size_t face_returns;      /* revisits to a unit already in hist_u[] */
    size_t lift_returns;      /* zero-progress revisits (no pin closed) */
    size_t skew_redirects;    /* Cayley J skew forward redirects fired */
} SolenoidLift;

typedef struct PinStack {
    struct PinBody *body;
    size_t open_pins;
    size_t closed_pins;
    size_t chiral_open;
    size_t delim_open;
    size_t step_open;
    size_t reply_syms;
    size_t content_units;
    bool just_closed;
    bool stopped_by_face;
} PinStack;

/* Host rollout hooks provided by fiber_pool.c so PinStack circulation runs over exact snapshots. */
typedef struct PinRolloutOps {
    void *(*snap_take)(struct Athena *a, const PinStack *ps);
    void (*snap_restore)(struct Athena *a, PinStack *ps, const void *snap);
    void (*snap_free)(void *snap);
    size_t (*probe_drive)(struct Athena *a, const PinStack *ps, size_t *drive, size_t cap);
    void (*step_sym)(struct Athena *a, PinStack *ps, size_t sym);
    size_t (*wave_suscept_q16)(const size_t *drive, size_t np, size_t wave);
} PinRolloutOps;

void smith_cayley_q32(size_t p, size_t q_mag, bool q_neg, size_t d, SmithPoint *out);
void smith_renewal_curve(const size_t *hist_u, size_t hist_n, size_t hist_cap, size_t hist_head,
                         size_t *open_pole_gap_q16, size_t *peak_gamma_q16);
const SmithState *pin_stack_smith(const PinStack *ps);
const SolenoidLift *pin_stack_lift(const PinStack *ps);

void pin_stack_init(PinStack *ps);
void pin_stack_reset(PinStack *ps);
void pin_stack_free(PinStack *ps);
void pin_stack_copy(PinStack *dst, const PinStack *src);
void pin_stack_begin_reply(PinStack *ps);

void pin_stack_observe(PinStack *ps, const struct Athena *a, size_t sym, bool in_reply);
bool pin_stack_apply_drive(const PinStack *ps, const struct Athena *a, size_t *drive, size_t np);
bool pin_stack_has_rf(const PinStack *ps);
bool pin_stack_context_rest(const struct Athena *a, const PinStack *ps, size_t sym,
                            const size_t *next_drive, size_t np);
bool pin_stack_should_close(const PinStack *ps, const struct Athena *a, size_t last_sym,
                            const size_t *next_drive, size_t np);

/* BoundaryDuality-faithful multi-fiber circulation selector: returns chosen symbol or NONE. */
size_t pin_circulate_select(struct Athena *a, PinStack *ps, const PinRolloutOps *ops,
                            const size_t *base_drive, size_t np, size_t k_fibers,
                            size_t max_rem, bool *forked_out);

#endif
