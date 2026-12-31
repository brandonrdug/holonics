/* planes.card.c: the plane steps on the card (planes.h). One thread holds one block of sixty-four lanes, so a warp of 32 threads
 * works 2,048 counts at once; plane k of block t lies at p[k * blocks + t], so the warp's threads read neighbouring words of one plane
 * together. The steps are planes.h's own, the ones the processor runs, compiled for the card. */
#include "card/kernel.h"
#include "planes/planes.h"

KERNEL planes_add_blocks(span *z, size_t wz, const span *a, size_t wa, const span *b, size_t wb, size_t blocks) {
    size_t t = thread_index();
    if (t < blocks) planes_add(z + t, wz, a + t, wa, b + t, wb, blocks);
}

KERNEL planes_raise_blocks(span *z, size_t w, const span *lanes, span *out, size_t blocks) {
    size_t t = thread_index();
    if (t < blocks) out[t] = planes_raise(z + t, w, lanes[t], blocks);
}

KERNEL planes_lower_blocks(span *z, size_t w, const span *lanes, span *emptied, span *refused, size_t blocks) {
    size_t t = thread_index();
    if (t < blocks) emptied[t] = planes_lower(z + t, w, lanes[t], refused + t, blocks);
}

KERNEL planes_order_blocks(span *below, span *same, span *above, const span *a, size_t wa, const span *b, size_t wb, size_t blocks) {
    size_t t = thread_index();
    if (t < blocks) planes_order(below + t, same + t, above + t, a + t, wa, b + t, wb, blocks);
}

KERNEL planes_tower_scan_blocks(PlanesTowerOps op) {
    size_t t = thread_index();
    if (t >= op.n_lanes) return;
    const unsigned char *buf = (const unsigned char *)op.data;
    size_t *row = (size_t *)op.out + t * PLANES_TOWER_STRIDE;
    for (size_t j = 0; j < PLANES_TOWER_STRIDE; j++) row[j] = 0;
    for (size_t b = t; b < op.n_blocks; b += op.n_lanes)
        planes_scan_block(buf, op.n_bytes, op.stride_blk ? ((b << 1) + 1) : b, row);
}

#ifndef __NVPTX__
CARD_RUN(planes_tower_scan_blocks, PlanesTowerOps)
const CardLane planes_lanes[] = {
    {"planes_tower_scan_blocks", planes_tower_scan_blocks_lane},
    {NULL, NULL}
};
#endif
