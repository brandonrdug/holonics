/* planes.cu: the plane steps on the card (planes.h). One thread holds one block of sixty-four lanes, so a warp of 32 threads works
 * 2,048 counts at once; plane k of block t lies at p[k * blocks + t], so the warp's threads read neighbouring words of one plane
 * together. The steps are planes.h's own, the ones the processor runs. */
#include "planes/planes.h"

static __device__ u32 thread_index(void) { return blockIdx.x * blockDim.x + threadIdx.x; }

extern "C" __global__ void planes_add_blocks(u64 *z, u32 wz, const u64 *a, u32 wa, const u64 *b, u32 wb, u32 blocks) {
    u32 t = thread_index();
    if (t < blocks) planes_add(z + t, wz, a + t, wa, b + t, wb, blocks);
}

extern "C" __global__ void planes_raise_blocks(u64 *z, u32 w, const u64 *lanes, u64 *out, u32 blocks) {
    u32 t = thread_index();
    if (t < blocks) out[t] = planes_raise(z + t, w, lanes[t], blocks);
}

extern "C" __global__ void planes_lower_blocks(u64 *z, u32 w, const u64 *lanes, u64 *emptied, u64 *refused, u32 blocks) {
    u32 t = thread_index();
    if (t < blocks) emptied[t] = planes_lower(z + t, w, lanes[t], refused + t, blocks);
}

extern "C" __global__ void planes_order_blocks(u64 *below, u64 *same, u64 *above, const u64 *a, u32 wa, const u64 *b, u32 wb,
                                               u32 blocks) {
    u32 t = thread_index();
    if (t < blocks) planes_order(below + t, same + t, above + t, a + t, wa, b + t, wb, blocks);
}
