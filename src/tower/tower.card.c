/* tower.card.c: parallel spatial vision kernels for processor stand-in and RTX 4080 SUPER (NVPTX).
 *
 * 1. tower_vision_edge_sweep: one lane per pixel. Computes 4-orientation unsigned opposing-flux wave gradients across
 *    grayscale or multi-channel RGB fields, total edge flux, and dominant local orientation.
 * 2. tower_stereo_depth_sweep: one lane per pixel. Evaluates exact unsigned L1 wave annihilation heat across
 *    horizontal disparities d in [0..max_disp] over a local patch to recover binocular depth.
 */
#include "card/kernel.h"
#include "tower/tower.h"

enum { ORI_X = 0, ORI_Y, ORI_D1, ORI_D2, ORI_COUNT };

static inline size_t udiff(size_t a, size_t b) { return a >= b ? a - b : b - a; }

KERNEL tower_vision_edge_sweep(TowerEdgeOps o) {
    size_t idx = thread_index();
    size_t total = o.width * o.height;
    if (idx >= total) return;

    size_t *ogx = (size_t *)o.out_gx;
    size_t *ogy = (size_t *)o.out_gy;
    size_t *ogd1 = (size_t *)o.out_gd1;
    size_t *ogd2 = (size_t *)o.out_gd2;
    size_t *omag = (size_t *)o.out_mag;
    size_t *oori = (size_t *)o.out_ori;

    size_t r = idx / o.width, c = idx % o.width;
    if (!r || !c || r + 1 >= o.height || c + 1 >= o.width || !o.channels) {
        ogx[idx] = 0, ogy[idx] = 0, ogd1[idx] = 0, ogd2[idx] = 0, omag[idx] = 0, oori[idx] = ORI_X;
        return;
    }

    const size_t *px = (const size_t *)o.pixels;
    size_t W = o.width, C = o.channels;
    size_t gx = 0, gy = 0, gd1 = 0, gd2 = 0;
    for (size_t ch = 0; ch < C; ch++) {
        size_t l = px[(r * W + (c - 1)) * C + ch];
        size_t ri = px[(r * W + (c + 1)) * C + ch];
        size_t u = px[((r - 1) * W + c) * C + ch];
        size_t d = px[((r + 1) * W + c) * C + ch];
        size_t ul = px[((r - 1) * W + (c - 1)) * C + ch];
        size_t ur = px[((r - 1) * W + (c + 1)) * C + ch];
        size_t dl = px[((r + 1) * W + (c - 1)) * C + ch];
        size_t dr = px[((r + 1) * W + (c + 1)) * C + ch];
        gx += udiff(ri, l);
        gy += udiff(d, u);
        gd1 += udiff(dr, ul);
        gd2 += udiff(dl, ur);
    }
    gx /= C, gy /= C, gd1 /= C, gd2 /= C;
    ogx[idx] = gx, ogy[idx] = gy, ogd1[idx] = gd1, ogd2[idx] = gd2;
    omag[idx] = gx + gy + gd1 + gd2;

    size_t best_o = ORI_X, best_v = gx;
    if (gy > best_v) best_v = gy, best_o = ORI_Y;
    if (gd1 > best_v) best_v = gd1, best_o = ORI_D1;
    if (gd2 > best_v) best_o = ORI_D2;
    oori[idx] = best_o;
}

KERNEL tower_stereo_depth_sweep(TowerStereoOps o) {
    size_t idx = thread_index();
    size_t total = o.width * o.height;
    if (idx >= total) return;

    size_t *odisp = (size_t *)o.out_disp;
    size_t W = o.width, H = o.height, rad = o.radius;
    size_t r = idx / W, c = idx % W;
    if (r < rad || r + rad >= H || c < rad || c + rad >= W) {
        odisp[idx] = 0;
        return;
    }

    const size_t *L = (const size_t *)o.left_px;
    const size_t *R = (const size_t *)o.right_px;
    size_t best_d = 0, best_h = NONE;
    size_t win = (rad << 1) + 1;

    for (size_t d = 0; d <= o.max_disp; d++) {
        if (c < rad + d) break;
        size_t heat = 0;
        for (size_t yr = 0; yr < win; yr++) {
            size_t rr = r + yr - rad;
            size_t base_l = rr * W + (c - rad);
            size_t base_r = rr * W + (c - rad - d);
            for (size_t xc = 0; xc < win; xc++) {
                heat += udiff(L[base_l + xc], R[base_r + xc]);
            }
        }
        if (heat < best_h) best_h = heat, best_d = d;
    }
    odisp[idx] = best_d;
}

#ifndef __NVPTX__
CARD_RUN(tower_vision_edge_sweep, TowerEdgeOps)
CARD_RUN(tower_stereo_depth_sweep, TowerStereoOps)
const CardLane tower_lanes[] = {
    {"tower_vision_edge_sweep", tower_vision_edge_sweep_lane},
    {"tower_stereo_depth_sweep", tower_stereo_depth_sweep_lane},
    {NULL, NULL},
};
#endif
