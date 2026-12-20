/* The cells of the last unit are measured in the indexed history.
 * On each edge the population can only decrease. An equal edge
 * has the very same occurrences under every later selection. */
#include "hold/region.h"
#include "planes/planes.h"
#include <stdbit.h>

typedef struct {
    size_t parent, site, here;
    PlaceMass mass;
} Support;

struct Region {
    /* One bit per unit position. Each place starts on its own span.
     * Nonempty spelling nodes address shared support records. */
    size_t *offset, groups, *address, room;
    span *one, *pair;
    size_t units, sites, price, peak;
    Support *support;
    size_t n, cap, *changed, active, changed_cap;
    RegionOffer offer;
    size_t offer_cap;
};

void region_free(Region *d) {
    if (!d) return;
    free(d->offset), free(d->address), free(d->support), free(d->changed);
    free(d->one), free(d->pair), free(d->offer.port), free(d);
}

static const size_t *region_seq(const Hold *t, size_t j) {
    return j == t->here ? t->seq : t->place[j].seq;
}

static size_t distinct(Region *d, size_t parent, size_t count) {
    if (!count) return 0; /* record zero means absent */
    if (parent && count == d->support[parent].mass.ground) return parent;
    d->support = room_for(d->support,&d->cap,d->n+1,sizeof *d->support);
    d->support[d->n] = (Support){.parent=parent,.mass.ground=count};
    return d->n++;
}

/* Addresses can be recycled. Work back from the named units
 * and then forward in path order, irrespective of node order.
 * The same array holds through-counts until the bit is set. */
static void fold(Region *d, const Runs *r, const size_t *node, const size_t *hits, size_t n) {
    size_t *v = d->address, *path = NULL, cap = 0;
    BitField known = {0};
    d->n = 1;
    v[0] = distinct(d,0,v[0]);
    bf_set(&known,0);
    for (size_t u = 0; u < n; u++) {
        if (!hits[u] || !node[u]) continue;
        size_t i = node[u], depth = 0;
        while (!bf_has(&known,i)) {
            path = room_for(path,&cap,depth+1,sizeof *path);
            path[depth++] = i, i = r->node[i].parent;
        }
        size_t parent = v[i];
        while (depth) {
            i = path[--depth];
            parent = v[i] = distinct(d,parent,v[i]);
            bf_set(&known,i);
        }
    }
    free(path), bf_free(&known);
}

static Region *region_init(const Hold *t, const Runs *r, const size_t *node, size_t units) {
    const Crossings *c = &t->past;
    Region *d = nought(1,sizeof *d);
    d->room = r->n_nodes;
    d->address = nought(d->room,sizeof *d->address);
    d->units = t->n_sym;
    d->offset = nought(c->places+1,sizeof *d->offset);
    size_t *hits = nought(d->units,sizeof *hits);
    for (size_t u = 0; u < d->units; u++) hits[u] = c->start[u+1]-c->start[u];
    /* Drop every left-censored opportunity from the ground. */
    for (size_t j = 0; j < c->places; j++) {
        const size_t *v = region_seq(t,j);
        size_t len = c->length[j];
        for (size_t i = 0; i < t->span && i < len; i++) hits[v[i]]--;
        size_t blocks = len ? 1+(len-1)/SPAN_PLACES : 0;
        d->offset[j+1] = hold_sum(d->offset[j],blocks,"the support of the cuts");
    }
    d->groups = d->offset[c->places];
    d->one = nought(d->groups,sizeof *d->one), d->pair = nought(d->groups,sizeof *d->pair);
    size_t names = d->units < units ? d->units : units;
    for (size_t u = 0; u < names; u++) {
        if (!hits[u] || !node[u]) continue;
        for (size_t i = node[u];; i = r->node[i].parent) {
            d->address[i] += hits[u];
            if (!i) break;
        }
    }
    fold(d,r,node,hits,names);
    free(hits);
    return d;
}

/* A cue j units back in the question marks the following span
 * j units later in each saved passage. Use the latest occurrence
 * of each question cue. Merge that cue's overlapping intervals
 * before asking where two distinct cues were present together. */
static void cover_region(Region *d, const Hold *t, const size_t *q, size_t n) {
    const Crossings *a = &t->past;
    memset(d->one,0,d->groups*sizeof *d->one);
    memset(d->pair,0,d->groups*sizeof *d->pair);
    d->sites = 0;
    if (n > a->stride-t->span) q += n-(a->stride-t->span), n = a->stride-t->span;
    BitField tested = {0};
    size_t regions = a->start[d->units]/t->span;
    d->price = hold_places(regions);
    d->peak = 0;
    if (n <= 1 || regions <= 1) return;
    size_t width = hold_places(hold_product(n,d->price,"a cue score"));
    span *bits = nought(hold_product(d->groups,width,"the cuts"),sizeof *bits);
    for (size_t j = 0; j < n; j++) {
        size_t u = q[n-1-j];
        if (u >= d->units) continue;
        size_t x = a->start[u], end = a->start[u+1];
        if (x == end || end-x >= regions) continue;
        if (bf_has(&tested,u)) continue;
        bf_set(&tested,u);
        size_t value = hold_places(regions/(end-x));
        size_t place = NONE, to = 0;
        for (; x < end; x++) {
            size_t p = a->at[x]/a->stride, k = a->at[x]%a->stride+1;
            if (j >= a->length[p]-k) continue;
            k += j;
            if (p != place) place = p, to = t->span;
            size_t from = k > to ? k : to;
            to = k+t->span;
            if (to > a->length[p]) to = a->length[p];
            while (from < to) {
                size_t at = d->offset[p]+from/SPAN_PLACES, off = from%SPAN_PLACES;
                size_t take = SPAN_PLACES-off < to-from ? SPAN_PLACES-off : to-from;
                span mask = (~(span)0 >> (SPAN_PLACES-take)) << off;
                d->pair[at] |= d->one[at] & mask;
                d->one[at] |= mask;
                span *sum = bits+width*at, carry = 0;
                size_t price = value;
                for (size_t b = 0; b < width && (price || carry); b++) {
                    sum[b] = plane_add(sum[b],price & 1 ? mask : 0,&carry);
                    price >>= 1;
                }
                if (carry || price) refuse("a mark past the highest plane");
                from += take;
            }
        }
    }
    bf_free(&tested);
    /* Cap the price at the score witnessed at two different
     * places. Stop once they can pay the entire price. */
    size_t high = 0;
    for (size_t j = 0; j < a->places; j++) {
        size_t mark = 0;
        for (size_t i = d->offset[j]; i < d->offset[j+1]; i++) {
            span pool = d->pair[i];
            if (!pool) continue;
            const span *p = bits+i*width;
            size_t m = 0;
            for (size_t k = width; k--;) {
                span left = pool & p[k];
                if (left) pool = left, m |= (size_t)1<<k;
            }
            if (m > mark) mark = m;
        }
        if (mark > high) d->peak = high, high = mark;
        else if (mark > d->peak) d->peak = mark;
        if (d->peak >= d->price) { d->peak = d->price; break; }
    }
    for (size_t j = 0; j < a->places && d->peak; j++) {
        span present = 0;
        for (size_t i = d->offset[j]; i < d->offset[j+1]; i++) {
            if (!d->pair[i]) continue;
            span mask = ~(span)0;
            for (size_t k = 0; k < width; k++) {
                if (d->peak>>k & 1) mask &= bits[i*width+k]; else mask |= bits[i*width+k];
            }
            d->pair[i] &= mask, present |= d->pair[i];
        }
        d->sites += present != 0;
    }
    free(bits);
}

/* Ground depends only on the indexed history. Build it before
 * independent readings are forked so they inherit the same
 * populations. No selection or scratch is copied into a state. */
void region_prepare(Hold *t, const Runs *r, const size_t *node, size_t units) {
    if (t->past.start && t->span && !t->past.region)
        t->past.region = region_init(t,r,node,units);
}

/* Visit each place together. A support shared along an unbranched
 * run receives one count per visit, regardless of the run's length. */
void region_select(Hold *t, const Runs *r, const size_t *node, size_t units, const size_t *q, size_t n) {
    region_prepare(t,r,node,units);
    Region *d = t->past.region;
    if (!d) return;
    for (size_t i = 0; i < d->active; i++) {
        PlaceMass *z = &d->support[d->changed[i]].mass;
        z->count = z->largest = 0;
    }
    d->active = 0;
    cover_region(d,t,q,n);
    if (d->sites <= 1) return;
    const span *bits = d->pair;
    for (size_t j = 0; j < t->past.places; j++) {
        const size_t *v = region_seq(t,j);
        size_t base = d->offset[j];
        for (size_t i = base; i < d->offset[j+1]; i++) {
            for (span a = bits[i]; a; a &= a-1) {
                size_t u = v[(i-base)*SPAN_PLACES+stdc_trailing_zeros(a)];
                if (u >= units || !node[u]) continue;
                if (node[u] >= d->room) refuse("a changed spelling in an indexed history");
                for (size_t k = d->address[node[u]]; k; k = d->support[k].parent) {
                    Support *s = d->support+k;
                    if (!s->mass.count) {
                        d->changed = room_for(d->changed,&d->changed_cap,d->active+1,sizeof *d->changed);
                        d->changed[d->active++] = k;
                        s->site = j, s->here = 0;
                    }
                    if (j != s->site) s->site = j, s->here = 0;
                    if (++s->mass.count > s->mass.ground) refuse("a region outside the ground");
                    if (++s->here > s->mass.largest) s->mass.largest = s->here;
                }
            }
        }
    }
}

static PlaceMass reading(const Region *d, size_t at) {
    if (at >= d->room || !d->address[at]) return (PlaceMass){0};
    return d->support[d->address[at]].mass;
}

/* Quote the observed branches of a single prefix. The caller
 * excludes separators and the sensory band before application. */
RegionOffer *region_open(Hold *t, const Runs *r, size_t at, size_t kinds) {
    Region *d = t->past.region;
    if (!d || !d->active) return NULL;
    PlaceMass parent = reading(d,at);
    if (parent.count <= parent.largest || parent.count == parent.ground) return NULL;
    const Spelling *node = r->node+at;
    if (node->kid_len <= 1) return NULL;
    d->offer.port = room_for(d->offer.port,&d->offer_cap,kinds,sizeof *d->offer.port);
    memset(d->offer.port,0,kinds*sizeof *d->offer.port);
    d->offer.largest = parent.largest;
    for (size_t i = 0; i < node->kid_len; i++) {
        size_t k = r->kid[node->kid_off+i], x = r->node[k].sym;
        if (x < kinds) d->offer.port[x] = reading(d,k);
    }
    return &d->offer;
}
