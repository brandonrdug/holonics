#include "simplex/simplex.h"
#include <stdlib.h>

/* Compare both endpoints after removal of any whole place.
 * The weaker signal must still point in the same direction
 * against the ground and against the current reading. */
typedef struct { size_t receive, give; } Capacity;

typedef unsigned __int128 Two;

static Capacity capacity(PlaceMass hit, size_t ground, size_t tests, size_t lost,
                         size_t wave, size_t width) {
    if (!width || !hit.ground) return (Capacity){0};
    size_t left = tests-hit.largest, for_it = hit.count-hit.largest;
    if ((Two)for_it*ground > (Two)hit.ground*left) {
        Two x = (Two)wave*for_it, y = (Two)width*left;
        if (x > y) return (Capacity){.receive=(size_t)((x-y)*width/(x+y))};
    } else {
        left = tests-lost;
        if ((Two)hit.count*ground < (Two)hit.ground*left) {
            Two x = (Two)width*left, y = (Two)wave*hit.count;
            /* Bound the relative change against the smaller width.
             * For a gift d this says d*(x+y) <= (width-d)*(x-y),
             * or twice d times left is at most x-y. */
            if (x > y) return (Capacity){.give=(size_t)((x-y)/left >> 1)};
        }
    }
    return (Capacity){0};
}

/* The same live spelling branches are priced in all three readings.
 * The largest parent count and the sum of the individual maxima are
 * both upper bounds on the number that can leave. Take the smaller.
 * Either total of capacities is at most the wave. A count times two
 * widths therefore fits in two spans at the wave bound below. */
size_t simplex_region(const Simplex *s, size_t *drive) {
    const RegionOffer *r = s->region;
    size_t wave = 0, ground = 0, tests = 0, lost = 0;
    for (size_t p = 0; p < s->n_ports; p++) {
        PlaceMass h = r->port[s->port_sym[p]];
        if (!drive[p] || !h.ground) continue;
        wave += drive[p], ground += h.ground, tests += h.count, lost += h.largest;
    }
    if (lost > r->largest) lost = r->largest;
    if (tests <= lost || tests == ground) return 0;
    if (wave > (size_t)1 << (SPAN_PLACES >> 1)) refuse("an overfull region");
    size_t receive = 0, give = 0;
    Capacity *budget = nought(s->n_ports,sizeof *budget);
    for (size_t p = 0; p < s->n_ports; p++) {
        PlaceMass h = r->port[s->port_sym[p]];
        budget[p] = capacity(h,ground,tests,lost,wave,drive[p]);
        receive += budget[p].receive, give += budget[p].give;
    }
    size_t amount = receive < give ? receive : give;
    if (amount) {
        Quota up = {amount,receive,0}, down = {amount,give,0};
        size_t taken = 0, granted = 0;
        for (size_t p = 0; p < s->n_ports; p++) {
            size_t a = quota_take(&up,budget[p].receive), b = quota_take(&down,budget[p].give);
            if (a > budget[p].receive || b > budget[p].give || (b && b >= drive[p]))
                refuse("a transfer past a surviving observation");
            drive[p] += a, drive[p] -= b, taken += b, granted += a;
        }
        if (up.phase || down.phase || taken != amount || granted != amount)
            refuse("a missing part of a transfer");
    }
    free(budget);
    return amount;
}
