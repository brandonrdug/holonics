/* transport.card.c: card kernels for oriented-area contact dots (sm_89 PTX). */
#include "card/kernel.h"
#include "transport/transport.h"

KERNEL transport_dot(ContactOps op) {
    size_t t = thread_index(), i = t / op.count, j = t % op.count;
    if (i >= op.count || j > i) return;
    const word *x = (const word *)op.data;
    word *out = (word *)op.out;
    word c = packed_way(transport_dot_at(x + i, x + j, op.length, op.count));
    out[t] = c;
    if (i != j) out[j * op.count + i] = c;
}

#ifndef __NVPTX__
CARD_RUN(transport_dot, ContactOps)
const CardLane transport_lanes[] = {{"transport_dot", transport_dot_lane}, {NULL, NULL}};
#endif
