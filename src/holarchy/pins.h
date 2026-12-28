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

void pin_stack_init(PinStack *ps);
void pin_stack_reset(PinStack *ps);
void pin_stack_free(PinStack *ps);
void pin_stack_copy(PinStack *dst, const PinStack *src);

void pin_stack_observe(PinStack *ps, const struct Athena *a, size_t sym, bool in_reply);
bool pin_stack_apply_drive(const PinStack *ps, const struct Athena *a, size_t *drive, size_t np);
bool pin_stack_context_rest(const struct Athena *a, const PinStack *ps, size_t sym,
                            const size_t *next_drive, size_t np);
bool pin_stack_should_close(const PinStack *ps, const struct Athena *a, size_t last_sym,
                            const size_t *next_drive, size_t np);

/* BoundaryDuality-faithful multi-fiber circulation selector: returns chosen symbol or NONE. */
size_t pin_circulate_select(struct Athena *a, PinStack *ps, const PinRolloutOps *ops,
                            const size_t *base_drive, size_t np, size_t k_fibers,
                            size_t max_rem, bool *forked_out);

#endif
