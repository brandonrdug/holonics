/* Delay is a hypothesis about which observations can constrain one
 * another. A new direction cannot be evidence for its own alignment. */
#include "transport/alignment.h"
#include <stdlib.h>
#include <string.h>

struct Offset {
    Relation joint, output;
    size_t common, supported, refuted;
    bool confirmed;
};

void alignment_init(Alignment *s, size_t from, size_t to) {
    if (!from || !to) refuse("an alignment without two charts");
    *s = (Alignment){.from=from,.to=to,.width=hold_sum(from,to,"two clocks")};
    relation_init(&s->space,from,to);
}

static void retire(Alignment *s) {
    for (size_t i = 0; i < s->n; i++) {
        relation_free(&s->lag[i].joint);
        relation_free(&s->lag[i].output);
    }
    s->n = s->have = s->dropped = s->elected = s->waiting = 0, s->issued = false;
}

void alignment_free(Alignment *s) {
    retire(s);
    corroboration_free(&s->proof);
    relation_free(&s->space);
    free(s->lag), free(s->tail), free(s->pending);
    *s = (Alignment){0};
}

/* A repeated pair that projects to zero says nothing about the shared
 * directions. In particular padding does not count as confirmation. */
static bool contact(const Relation *r, const size_t *x) {
    bool any = false;
    for (size_t j = 0; j < r->to; j++) any |= x[j] != 0;
    if (!any || !r->lost) return any;
    Pair *q = nought(r->to,sizeof *q);
    if (!relation_read(r,NULL,x,q)) refuse("an undefined projection");
    any = false;
    for (size_t j = 0; j < r->to; j++) {
        any |= q[j].fore.n || q[j].back.n;
        pair_free(q+j);
    }
    free(q);
    return any;
}

static void compare(Offset *o, const size_t *y, const size_t *x) {
    Relation *r = &o->joint;
    o->confirmed = false;
    if (r->rank == r->width) return;
    size_t zero = 0, lost = r->lost;
    if (o->output.rank < r->to) (void)relation_hear(&o->output,x,&zero);
    if (relation_hear(r,y,x)) {
        /* An input we could already read acquired another compatible
         * output. The previous reading was too specific. */
        if (r->lost != lost) o->supported = 0, o->refuted++;
        o->common = o->output.rank - r->lost;
    } else if (o->common && contact(r,x)) o->supported++, o->confirmed = true;
}

static Ratio delay(size_t i) {
    size_t lag = (i+1) >> 1;
    return i&1 ? (Ratio){lag,0} : (Ratio){0,lag};
}

static size_t elected(const Alignment *s) {
    size_t best = NONE, rank = 0;
    for (size_t i = 0; i < s->n; i++) {
        const Offset *o = s->lag+i;
        size_t paid = (hold_places(s->ticks)+hold_places(((i+1)>>1)+1)) << 1;
        if (!o->common || o->supported <= o->refuted || o->supported - o->refuted <= paid) continue;
        if (o->common > rank) best = i, rank = o->common;
        else if (o->common == rank) best = NONE;
    }
    return best;
}

Registration alignment_read(const Alignment *s) {
    size_t best = elected(s);
    if (best == NONE || !s->issued) return (Registration){0};
    const Offset *o = s->lag+best;
    return (Registration){&s->space,delay(best),o->common,o->supported,o->refuted,&o->joint};
}

bool alignment_take(Alignment *s, Relation *out) {
    Registration a = alignment_read(s);
    if (!a.span) return false;
    *out = s->space;
    s->space = (Relation){0};
    relation_seal(out);
    alignment_free(s);
    return true;
}

void alignment_hear(Alignment *s, const size_t *y, const size_t *x) {
    size_t was = elected(s);
    s->ticks = hold_sum(s->ticks,1,"an alignment clock");
    size_t h = hold_places(s->ticks), count = ((s->have < h-1 ? s->have : h-1) << 1) + 1;
    s->lag = room_for(s->lag,&s->cap,count,sizeof *s->lag);
    while (s->n < count) {
        Offset *o = s->lag+s->n++;
        *o = (Offset){0};
        relation_init(&o->joint,s->from,s->to);
        relation_init(&o->output,s->to,1);
    }
    bool any = false;
    for (size_t i = 0; i < count; i++) {
        Offset *o = s->lag+i;
        Ratio lag = delay(i);
        size_t before = o->refuted;
        compare(o,lag.down ? s->tail+(lag.down-1)*s->width : y,
                  lag.up ? s->tail+(lag.up-1)*s->width+s->from : x);
        if (was == i && o->refuted != before) s->dropped = s->ticks;
        any |= o->common != 0;
    }
    size_t best = elected(s);
    /* An offset can become right after an entire interval of false
     * pairings. No part of that earlier history can be promoted on its
     * new authority. Keep just one interval of the elected pairs. */
    size_t key = best == NONE ? 0 : best+1;
    if (s->elected != key) s->elected = key, s->waiting = 0;
    if (best != NONE) {
        if (s->lag[best].confirmed) s->dropped = 0, s->issued = true;
        Ratio lag = delay(best);
        size_t terms = hold_product(h*h,s->width,"a confirmed interval");
        s->pending = room_for(s->pending,&s->reserved,terms,sizeof *s->pending);
        if (s->waiting == terms) {
            if (s->witnessed) corroborate(&s->proof,&s->space,s->pending,s->pending+s->from);
            else (void)relation_hear(&s->space,s->pending,s->pending+s->from);
            s->waiting -= s->width;
            memmove(s->pending,s->pending+s->width,s->waiting*sizeof *s->pending);
        }
        const size_t *u = lag.down ? s->tail+(lag.down-1)*s->width : y;
        const size_t *v = lag.up ? s->tail+(lag.up-1)*s->width+s->from : x;
        memcpy(s->pending+s->waiting,u,s->from*sizeof *u);
        memcpy(s->pending+s->waiting+s->from,v,s->to*sizeof *v);
        s->waiting += s->width;
    }
    if (s->issued && (!any || (s->dropped && s->ticks-s->dropped >= h*h))) {
        /* No shared directions remain, or an invalidated clock could
         * not earn its way back in a whole interval. Retire the clocks
         * while keeping the spatial span they actually established. */
        retire(s);
        s->starts++;
        return;
    }
    size_t length = hold_product(h,s->width,"a clock history");
    s->tail = room_for(s->tail,&s->room,length,sizeof *s->tail);
    if (s->have < h) s->have++;
    memmove(s->tail+s->width,s->tail,(s->have-1)*s->width*sizeof *x);
    memcpy(s->tail,y,s->from*sizeof *y);
    memcpy(s->tail+s->from,x,s->to*sizeof *x);
}
