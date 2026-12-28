/* pins.c: Epoch 2.0 contract stub for PinStack & tension/mutual-loss circulation (Track T3). */
#include "holarchy/pins.h"
#include "athena/athena.h"

#include <stdlib.h>

struct PinBody {
    size_t dummy;
};

void pin_stack_init(PinStack *ps) {
    *ps = (PinStack){0};
    ps->body = nought(1, sizeof *ps->body);
}

void pin_stack_reset(PinStack *ps) {
    if (!ps) return;
    struct PinBody *b = ps->body;
    *ps = (PinStack){.body = b};
    if (b) b->dummy = 0;
}

void pin_stack_free(PinStack *ps) {
    if (!ps) return;
    free(ps->body);
    *ps = (PinStack){0};
}

void pin_stack_copy(PinStack *dst, const PinStack *src) {
    if (!dst || !src) return;
    if (!dst->body) dst->body = nought(1, sizeof *dst->body);
    struct PinBody *b = dst->body;
    *dst = *src;
    dst->body = b;
    if (src->body) *dst->body = *src->body;
}

void pin_stack_observe(PinStack *ps, const Athena *a, size_t sym, bool in_reply) {
    (void)a, (void)sym;
    if (!ps) return;
    if (in_reply) ps->reply_syms++;
}

bool pin_stack_apply_drive(const PinStack *ps, const Athena *a, size_t *drive, size_t np) {
    (void)ps, (void)a, (void)drive, (void)np;
    return false;
}

bool pin_stack_context_rest(const Athena *a, const PinStack *ps, size_t sym,
                            const size_t *next_drive, size_t np) {
    (void)ps, (void)next_drive, (void)np;
    return athena_is_learned_rest(a, sym);
}

bool pin_stack_should_close(const PinStack *ps, const Athena *a, size_t last_sym,
                            const size_t *next_drive, size_t np) {
    (void)ps, (void)a, (void)last_sym, (void)next_drive, (void)np;
    return false;
}

size_t pin_circulate_select(Athena *a, PinStack *ps, const PinRolloutOps *ops,
                            const size_t *base_drive, size_t np, size_t k_fibers,
                            size_t max_rem, bool *forked_out) {
    (void)ps, (void)ops, (void)k_fibers, (void)max_rem;
    if (forked_out) *forked_out = false;
    if (!a || !base_drive || !np || !a->h.n) return NONE;
    const Simplex *m0 = &a->h.lv[0].m;
    size_t best_p = NONE, best_d = 0;
    for (size_t p = 0; p < np && p < m0->n_ports; p++)
        if (base_drive[p] > best_d) best_d = base_drive[p], best_p = p;
    return best_p != NONE ? m0->port_sym[best_p] : NONE;
}
