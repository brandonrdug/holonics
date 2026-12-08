/* planes.c: blocks of sixty-four counts on the processor (planes.h). */
#include "planes/planes.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void reserve(Block *b, size_t need) { b->plane = room_for(b->plane, &b->cap, need, sizeof *b->plane); }

static void widen(Block *b, size_t w) {   /* new planes above the top hold nought on every lane */
    reserve(b, w);
    for (; b->w < w; b->w++) b->plane[b->w] = 0;
}

static void trim(Block *b) { while (b->w && !b->plane[b->w - 1]) b->w--; }

void block_free(Block *b) { free(b->plane); *b = (Block){0}; }

void block_put(Block *b, size_t lane, const Count *x) {
    span need = count_width(x), bit = (span)1 << lane;
    widen(b, (size_t)need);
    for (size_t k = 0; k < b->w; k++) b->plane[k] = count_bit(x, k) ? b->plane[k] | bit : b->plane[k] & ~bit;
    trim(b);
}

void block_get(Count *x, const Block *b, size_t lane) {
    count_of(x, 0);
    Count place = {0};
    for (size_t k = b->w; k--;) {                       /* from the top: x 2 + the lane's digit */
        count_add(x, x, x);
        if (b->plane[k] >> lane & 1) count_of(&place, 1), count_add(x, x, &place);
    }
    count_free(&place);
}

void block_add(Block *z, const Block *a, const Block *b) {
    Block s = {0};
    size_t w = (a->w > b->w ? a->w : b->w) + 1;
    widen(&s, w);
    planes_add(s.plane, w, a->plane, a->w, b->plane, b->w, 1);
    trim(&s);
    free(z->plane), *z = s;
}

void block_raise(Block *z, span lanes) {
    span out = planes_raise(z->plane, z->w, lanes, 1);
    if (out) widen(z, z->w + 1), z->plane[z->w - 1] = out;
}

span block_lower(Block *z, span lanes, span *refused) {
    span emptied = planes_lower(z->plane, z->w, lanes, refused, 1);
    trim(z);
    return emptied;
}

void block_order(span *below, span *same, span *above, const Block *a, const Block *b) {
    planes_order(below, same, above, a->plane, a->w, b->plane, b->w, 1);
}
