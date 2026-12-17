/* Local time and the cost of changing a forecast. See docs/CROSSINGS.md. */
#include "holarchy/exposure.h"

/* A second forecast pays for a change from the first at a receiver's own
 * clock. The new account begins at 1. Its value is bounded above by the
 * likelihood ratio since it began, measured in complete binary places and
 * a lower bound on the remaining fraction. A negative excursion starts a
 * new account. Each possible starting tick j has an address of length
 * 2 bitlength(j). The current tick always pays at least that much. */
bool warrant_step(Warrant *w, size_t incumbent, size_t alternative) {
    size_t unit = (size_t)1 << HOLD_FRACTION;
    if (!incumbent || incumbent >= unit || !alternative || alternative >= unit) refuse("an unpriced alternative");
    w->tick = hold_sum(w->tick, 1, "a local clock");
    if (incumbent == alternative) return false;
    size_t lower = w->lower ? w->lower : unit;
    /* unit <= x < 2 unit^3. Renormalise only towards a smaller
     * claim, including the first step after a change of direction. */
    size_t x = lower * unit * alternative / incumbent;
    size_t high = hold_places(x) - 1, n = w->places + high;
    if (n < HOLD_FRACTION + HOLD_FRACTION) {
        w->places = w->lower = 0;
        return false;
    }
    w->places = n - (HOLD_FRACTION + HOLD_FRACTION);
    w->lower = x >> (high - HOLD_FRACTION);
    if (w->places < hold_places(w->tick) * (1 + 1)) return false;
    w->places = w->lower = 0;
    return true;
}

size_t exposure_rate(size_t hits, size_t n) {
    size_t unit = (size_t)1 << HOLD_FRACTION;
    if (hits > n) refuse("more returns than observations");
    size_t den = hold_sum(n, 1 + 1, "the two possible continuations");
    size_t q = (size_t)((unsigned __int128)(hits + 1) * unit / den);
    return q ? q : 1;
}

static size_t returned(size_t p, size_t y) {
    return y ? p : ((size_t)1 << HOLD_FRACTION) - p;
}

size_t exposure_share(size_t rate, size_t mass, size_t wave) {
    size_t unit = (size_t)1 << HOLD_FRACTION;
    if (!wave || mass > wave || rate >= unit) refuse("an invalid exposure");
    unsigned __int128 target = (unsigned __int128)rate * wave;
    unsigned __int128 present = (unsigned __int128)mass * unit;
    return target > present ? (size_t)((target-present)/(wave-mass)) : 0;
}

size_t reviewed(Reviews *v, size_t received, size_t revised, size_t world) {
    size_t unit = (size_t)1 << HOLD_FRACTION;
    if (!received || !revised || received >= unit || revised >= unit || (world != NONE && world > 1))
        refuse("a review with a closed exit");
    bool right = received > unit-received;
    size_t depth = hold_places(right ? unit-received : received);
    Review *cell = &v->by[right][depth];
    size_t chosen = cell->revise ? revised : received;
    if (world != NONE) {
        size_t other = cell->revise ? received : revised;
        if (warrant_step(&cell->clock, returned(chosen,world), returned(other,world))) cell->revise = !cell->revise;
    }
    return chosen;
}

size_t exposure(Exposure *s, const size_t *key, size_t n, size_t world, size_t *depth) {
    if (world != NONE && world > 1) refuse("a return outside a binary cut");
    bool learn = world != NONE;
    size_t k = 0, rate = (size_t)1 << (HOLD_FRACTION - 1), d = 0;
    if (learn && !s->address.n_nodes) runs_init(&s->address, 0);
    if (!s->address.n_nodes) {
        if (depth) *depth = 0;
        return rate;
    }
    /* A finer forecast is priced even when every intervening cut lost.
     * One new address per observation, so a rare event cannot grow an
     * entire chain. The world is read only after selecting the rate. */
    for (size_t i = 0; ; i++) {
        if (k >= s->room) s->by = nought_for(s->by, &s->room, k+1, sizeof *s->by);
        Distinction *a = s->by + k;
        size_t used = a->clock.tick, local = exposure_rate(a->hits, a->n);
        bool keep = !i || a->open;
        size_t before = keep ? local : rate;
        if (keep) d = i;
        if (learn) {
            if (i) {
                size_t other = keep ? rate : local;
                if (warrant_step(&a->clock, returned(before, world), returned(other, world))) {
                    a->open = !a->open;
                    if (a->open) s->opened++;
                    else s->closed++;
                }
            } else a->clock.tick = hold_sum(used, 1, "a source crossing");
            /* An era has no prescribed span. A candidate founded at a
             * loss can replace the historical counts by paying for its
             * start on this same clock. A losing candidate dissolves. */
            size_t recent = exposure_rate(a->new_hits, a->new_n);
            bool renew = warrant_step(&a->renewal, returned(local,world), returned(recent,world));
            a->hits += world, a->n++, a->new_hits += world, a->new_n++;
            if (renew) a->n = a->new_n, a->hits = a->new_hits, s->renewed++;
            if (!a->renewal.lower) a->new_n = a->new_hits = 0;
        }
        rate = before;
        if (i == n || (i && !used)) break;
        k = learn ? runs_child(&s->address, k, key[i], 0) : runs_find(&s->address, k, key[i]);
        if (k == NONE) break;
    }
    if (depth) *depth = d;
    return rate;
}

void exposure_free(Exposure *s) {
    runs_free(&s->address);
    free(s->by);
    *s = (Exposure){0};
}

/* Use the most frequently observed width of a completed wait as the
 * local time scale, breaking ties in favour of the incumbent. Even
 * without seeing the previous turn, once past the peak we know that
 * we are late. Only a witnessed origin can justify the finer reading.
 * Early and on-time in a fresh passage are provisional classifications. */
size_t cadence(Cadence *c, size_t elapsed, bool origin, size_t before, size_t cue, size_t world) {
    if (!elapsed) refuse("an approach of no duration");
    size_t width = hold_places(elapsed);
    if (!c->relative) {
        size_t key[] = {width,before,cue};
        return exposure(&c->rate,key,sizeof key / sizeof *key,world,NULL);
    }
    size_t phase = (width >= c->peak) + (size_t)(width > c->peak);
    size_t key[] = {phase,before,cue,width};
    size_t p = exposure(&c->rate,key,sizeof key / sizeof *key - !origin,world,NULL);
    if (world == 1 && origin) {
        c->arrivals = nought_for(c->arrivals,&c->room,width+1,sizeof *c->arrivals);
        if (++c->arrivals[width] > c->arrivals[c->peak]) c->peak = width;
    }
    return p;
}

void cadence_free(Cadence *c) {
    exposure_free(&c->rate);
    free(c->arrivals);
    *c = (Cadence){0};
}
