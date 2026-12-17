#include "card/kernel.h"
#include "transport/transport.h"

/* One pair of paths per lane. Each projected vector has squared norm at most CONTACT_ONE^2,
 * so by Cauchy even the sum of the magnitudes fits. The two arms never wrap. */
KERNEL transport_dot(ContactOps op) {
    size_t t = thread_index(), i = t / op.count, j = t % op.count;
    if (i >= op.count || j > i) return;
    const word *x = (const word *)op.data;
    word *out = (word *)op.out;
    word c = packed_way(transport_dot_at(x+i, x+j, op.length, op.count));
    out[t] = c;
    if (i != j) out[j*op.count + i] = c;
}

#ifndef __NVPTX__
CARD_RUN(transport_dot, ContactOps)
const CardLane transport_lanes[] = {{"transport_dot", transport_dot_lane}, {NULL, NULL}};
#endif
