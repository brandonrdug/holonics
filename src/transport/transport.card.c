#include "card/kernel.h"
#include "transport/comparison.h"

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

/* All edges read the same turn. Split the coordinates across lanes,
 * then coalesce the two exact partial sums before releasing any bits. */
KERNEL comparison_parts(ComparisonOps op) {
    size_t t = thread_index(), e = t / op.lanes;
    if (e < op.edges)
        ((Ratio *)op.partial)[t] = edge_partial((const Ratio *)op.weight + e*op.width,
            (const word *)op.input, t % op.lanes, op.width, op.lanes);
}

KERNEL comparison_sum(ComparisonOps op) {
    size_t e = thread_index();
    if (e >= op.edges) return;
    const Ratio *p = (const Ratio *)op.partial + e*op.lanes;
    Ratio sum = {0};
    for (size_t i = 0; i < op.lanes; i++) sum.up += p[i].up, sum.down += p[i].down;
    ((Ratio *)op.response)[e] = edge_response(sum);
}

KERNEL comparison_learn(ComparisonOps op) {
    size_t t = thread_index(), row = t / op.width, k = t % op.width;
    size_t j = row < op.name ? row : row + 1, e = edge_index(op.name, j);
    if (e >= op.edges) return;
    Ratio step = edge_impulse(((const Ratio *)op.response)[e], op.name > j);
    Ratio *w = (Ratio *)op.weight + e*op.width + k;
    *w = edge_deposit(*w, ((const word *)op.input)[k], step);
}

#ifndef __NVPTX__
CARD_RUN(transport_dot, ContactOps)
CARD_RUN(comparison_parts, ComparisonOps)
CARD_RUN(comparison_sum, ComparisonOps)
CARD_RUN(comparison_learn, ComparisonOps)
const CardLane transport_lanes[] = {
    {"transport_dot", transport_dot_lane}, {"comparison_parts", comparison_parts_lane},
    {"comparison_sum", comparison_sum_lane}, {"comparison_learn", comparison_learn_lane},
    {NULL, NULL}
};
#endif
