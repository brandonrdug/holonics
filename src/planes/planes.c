/* planes.c: blocks of sixty-four counts on the processor (planes.h). */
#include "planes/planes.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void reserve(Block *b, u32 need) {
    if (need <= b->cap) return;
    u32 c = b->cap ? b->cap : 1;
    while (c < need) c *= 2;
    u64 *p = realloc(b->plane, (size_t)c * sizeof *p);
    if (!p) { fputs("planes: out of memory\n", stderr); exit(1); }
    b->plane = p, b->cap = c;
}

static void widen(Block *b, u32 w) {   /* new planes above the top hold nought on every lane */
    reserve(b, w);
    for (; b->w < w; b->w++) b->plane[b->w] = 0;
}

static void trim(Block *b) { while (b->w && !b->plane[b->w - 1]) b->w--; }

void block_free(Block *b) { free(b->plane); *b = (Block){0}; }

void block_put(Block *b, u32 lane, const Count *x) {
    u64 need = count_width(x), bit = (u64)1 << lane;
    widen(b, (u32)need);
    for (u32 k = 0; k < b->w; k++) b->plane[k] = count_bit(x, k) ? b->plane[k] | bit : b->plane[k] & ~bit;
    trim(b);
}

void block_get(Count *x, const Block *b, u32 lane) {
    count_of(x, 0);
    Count place = {0};
    for (u32 k = b->w; k--;) {                       /* from the top: x 2 + the lane's digit */
        count_add(x, x, x);
        if (b->plane[k] >> lane & 1) count_of(&place, 1), count_add(x, x, &place);
    }
    count_free(&place);
}

void block_add(Block *z, const Block *a, const Block *b) {
    Block s = {0};
    u32 w = (a->w > b->w ? a->w : b->w) + 1;
    widen(&s, w);
    planes_add(s.plane, w, a->plane, a->w, b->plane, b->w, 1);
    trim(&s);
    free(z->plane), *z = s;
}

void block_raise(Block *z, u64 lanes) {
    u64 out = planes_raise(z->plane, z->w, lanes, 1);
    if (out) widen(z, z->w + 1), z->plane[z->w - 1] = out;
}

u64 block_lower(Block *z, u64 lanes, u64 *refused) {
    u64 emptied = planes_lower(z->plane, z->w, lanes, refused, 1);
    trim(z);
    return emptied;
}

void block_order(u64 *below, u64 *same, u64 *above, const Block *a, const Block *b) {
    planes_order(below, same, above, a->plane, a->w, b->plane, b->w, 1);
}
