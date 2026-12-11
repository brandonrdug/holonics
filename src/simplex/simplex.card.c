/* simplex.card.c: the medium's face sweep and her writing's sweeps over every port, plain C23 for both media. One lane a face
 * sigma = (u0, u1) -> v: it fires where u0 was active the moment before and u1 is active now, and hands on the lesser of their two
 * waves. */
#include "card/kernel.h"
#include "simplex/simplex.h"

KERNEL simplex_propagate_faces(SimplexOps o) {
    size_t f = thread_index();
    if (f >= o.n_faces) return;
    const span *prev_bf = (const span *)o.prev_bf, *act_bf = (const span *)o.act_bf;
    const size_t *prev_wave = (const size_t *)o.prev_wave, *v_wave = (const size_t *)o.v_wave;
    const size_t *f_u0 = (const size_t *)o.f_u0, *f_u1 = (const size_t *)o.f_u1;
    size_t *f_out = (size_t *)o.f_out;
    size_t u0 = f_u0[f], u1 = f_u1[f], w0 = u0 / SPAN_PLACES, w1 = u1 / SPAN_PLACES;
    f_out[f] = 0;
    if (w0 >= o.bf_words || w1 >= o.bf_words) return;
    if (!((prev_bf[w0] >> (u0 % SPAN_PLACES)) & (span)1) || !((act_bf[w1] >> (u1 % SPAN_PLACES)) & (span)1)) return;
    size_t a0 = prev_wave[u0], a1 = v_wave[u1];
    f_out[f] = a0 < a1 ? a0 : a1;
}

/* ---- her writing: the flow over every port, its drive, and the pick's running sums ---------------------------------------- */

#define ADD(p, v) __atomic_fetch_add((p), (v), __ATOMIC_RELAXED)

static size_t *at(size_t a) { return (size_t *)a; }

static size_t checked_sum(size_t a, size_t b) {
    size_t z;
    if (ckd_add(&z, a, b)) CARD_STOP();
    return z;
}

static size_t dealt_on(size_t held, size_t total, size_t shift, size_t run) { /* the floor of a junction's running share at run */
    size_t z;
    if (ckd_mul(&z, held, run >> shift)) CARD_STOP();
    return z / (total >> shift);
}

/* Port p's flow: the ground's share and each stretch's, off their discounted counts before it, and the wave left over spread. */
KERNEL simplex_write_flow(WriteOps o) {
    size_t p = thread_index();
    if (p >= o.n_ports) return;
    size_t f = o.base + (p < o.rest ? 1 : 0);
    const size_t *g = at(o.ground_run);
    if (o.g_held && p < o.ground_len)
        f = checked_sum(f, dealt_on(o.g_held, o.g_total, o.g_shift, g[p + 1]) - dealt_on(o.g_held, o.g_total, o.g_shift, g[p]));
    for (size_t k = 0; k < o.n_stretch; k++) {
        const Deal d = ((const Deal *)o.stretch_deal)[k];
        const size_t *r = at(o.stretch_run) + k * o.stride;
        if (d.held && p < at(o.stretch_len)[k])
            f = checked_sum(f, dealt_on(d.held, d.total, d.shift, r[p + 1]) - dealt_on(d.held, d.total, d.shift, r[p]));
    }
    at(o.flow)[p] = f;
}

/* The few shares the processor dealt: the wave's path's junctions and what is lent. */
KERNEL simplex_write_add(WriteOps o) {
    size_t i = thread_index();
    if (i >= o.n_sp) return;
    ADD(&at(o.flow)[at(o.sp_port)[i]], at(o.sp_flow)[i]);
}

KERNEL simplex_write_gather(WriteOps o) {
    size_t i = thread_index();
    if (i >= o.n_gather) return;
    at(o.gathered)[i] = at(o.flow)[at(o.gather)[i]];
}

static size_t tilt_of(WriteOps o, size_t p) { /* port p's tilt, weighed by its key's weight, to 2^-16 */
    size_t t = o.tilt ? at(o.tilt)[p] : (size_t)1 << (SPAN_PLACES >> 1 >> 1);
    if (o.key && ckd_mul(&t, t, at(o.weight)[at(o.key)[p]])) CARD_STOP();
    return o.key ? t >> (SPAN_PLACES >> 1 >> 1) : t;
}

/* Each port's drive: its flow met by itself (its top half squared), or alone; with a tilt, their sum and the most tilt. */
KERNEL simplex_write_drive(WriteOps o) {
    size_t p = thread_index();
    if (p >= o.n_ports) return;
    size_t f = at(o.flow)[p], h = f >> (SPAN_PLACES >> 1 >> 1), d;
    if (o.alone) d = f;
    else if (ckd_mul(&d, h, h)) CARD_STOP();
    at(o.drive)[p] = d;
    if (o.tilt || o.key) ADD(&at(o.red)[0], d), __atomic_fetch_max(&at(o.red)[1], tilt_of(o, p), __ATOMIC_RELAXED);
}

KERNEL simplex_write_tilt(WriteOps o) {
    size_t p = thread_index();
    if (p >= o.n_ports) return;
    size_t d;
    if (ckd_mul(&d, at(o.drive)[p] >> o.shift, tilt_of(o, p))) CARD_STOP();
    at(o.drive)[p] = d;
}

/* A block of ports' drives: their sum, their most and the first port holding it, for the pick's running sums. */
KERNEL simplex_write_blocks(WriteOps o) {
    size_t b = thread_index();
    if (b >= o.n_blocks) return;
    size_t from = b * o.block, to = from + o.block < o.n_ports ? from + o.block : o.n_ports, total = 0, most = from;
    const size_t *d = at(o.drive);
    for (size_t p = from; p < to; p++) {
        total = checked_sum(total, d[p]);
        if (d[p] > d[most]) most = p;
    }
    size_t *out = at(o.blocks); /* the sums, the mosts, their ports */
    out[b] = total, out[o.n_blocks + b] = d[most], out[(o.n_blocks << 1) + b] = most;
}

#ifndef __NVPTX__
CARD_RUN(simplex_propagate_faces, SimplexOps)
CARD_RUN(simplex_write_flow, WriteOps)
CARD_RUN(simplex_write_add, WriteOps)
CARD_RUN(simplex_write_gather, WriteOps)
CARD_RUN(simplex_write_drive, WriteOps)
CARD_RUN(simplex_write_tilt, WriteOps)
CARD_RUN(simplex_write_blocks, WriteOps)
const CardLane simplex_lanes[] = {
    {"simplex_propagate_faces", simplex_propagate_faces_lane},
    {"simplex_write_flow", simplex_write_flow_lane},
    {"simplex_write_add", simplex_write_add_lane},
    {"simplex_write_gather", simplex_write_gather_lane},
    {"simplex_write_drive", simplex_write_drive_lane},
    {"simplex_write_tilt", simplex_write_tilt_lane},
    {"simplex_write_blocks", simplex_write_blocks_lane},
    {NULL, NULL},
};
#endif
