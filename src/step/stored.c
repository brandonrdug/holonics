/* stored.c: the network to a store and back (store.h). Every pool goes as it lies, each field a tensor, so a network read back is
 * the network written, room and all: the run goes on as if it had not stopped. The wiring comes home from the card first. */
#include "step.h"
#include "store/store.h"

#include <stdbit.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

const char *net_trip;
static u64 trips;

#define PUT(s, name, pool, count, field) store_put((s), (name), (count), (pool) ? (const void *)&(pool)[0].field : NULL, sizeof *(pool), sizeof (pool)[0].field)
#define GET(s, name, pool, count, field) store_get((s), (name), (count), (pool) ? (void *)&(pool)[0].field : NULL, sizeof *(pool), sizeof (pool)[0].field)
#define WORD(s, name, x) store_put((s), (name), 1, &(x), sizeof (x), sizeof (x))
#define READ(s, name, x) store_get((s), (name), 1, &(x), sizeof (x), sizeof (x))
#define ALL(s, name, n, p) store_put((s), (name), (n), (p), sizeof *(p), sizeof *(p))   /* n values lying side by side */
#define ALL_GET(s, name, n, p) store_get((s), (name), (n), (p), sizeof *(p), sizeof *(p))

static void *pool(u64 n, size_t size) {
    void *p = calloc(n ? (size_t)n : 1, size);
    if (!p) { fputs("step: out of memory\n", stderr); exit(1); }
    return p;
}

static u32 fits(u64 n, const char *what) {      /* a pool's length, which the network keeps in a word */
    if (n > UINT32_MAX) refuse(what);
    return (u32)n;
}

u64 net_store(Net *n, const char *path) {
    const char *why;
    Store *s = store_new(path, n->crew, &why);
    if (!s) fprintf(stderr, "step: %s: %s\n", path, why), exit(1);
    net_home(n);
    u32 R = n->nrings, nw = 0, nr = 0, nt = 0;
    for (u32 r = 0; r < R; r++) nw += n->ring[r].nwait, nr += n->ring[r].nroad, nt += n->ring[r].turns.n;
    u32 *waits = pool(R, sizeof *waits), *roads = pool(R, sizeof *roads), *spare = pool(R, sizeof *spare), *limbs = pool(R, sizeof *limbs);
    Wait *wait = pool(nw, sizeof *wait);
    Road *road = pool(nr, sizeof *road);
    u64 *turn = pool(nt, sizeof *turn);
    Pile *queue = pool(n->inflight, sizeof *queue);
    for (u32 r = 0, a = 0, b = 0, c = 0; r < R; r++) {  /* each ring's own pools, one after another; room no place holds is nought */
        const Ring *g = &n->ring[r];
        waits[r] = g->nwait, roads[r] = g->nroad, spare[r] = g->spare, limbs[r] = g->turns.n;
        if (g->nwait) memcpy(wait + a, g->wait, (size_t)g->nwait * sizeof *wait);
        for (u32 j = 0; j < g->len; j++) {
            const Place *x = &n->place[g->base + j];
            if (x->roads) memcpy(road + b + x->road, g->road + x->road, (size_t)x->roads * sizeof *road);
        }
        if (g->turns.n) memcpy(turn + c, g->turns.limb, (size_t)g->turns.n * sizeof *turn);
        a += g->nwait, b += g->nroad, c += g->turns.n;
    }
    Reach *reach = pool(n->nreach, sizeof *reach);    /* the reach pool read whole as each contact holds it; room none holds is nought */
    net_unpacked(n, reach);
    Wiring *wiring = pool(n->ncontacts, sizeof *wiring);
    net_unwired(n, wiring);
    for (u32 j = 0; j < n->inflight; j++) queue[j] = n->queue[(n->head + j) & (n->queuecap - 1)];
    WORD(s, "net.learn", n->learn), WORD(s, "net.frames", n->frames), WORD(s, "net.regions", n->regions);
    WORD(s, "net.defer", n->defer), WORD(s, "net.segno", n->segno), WORD(s, "net.piles", n->piles);
    WORD(s, "net.segments", n->segments), WORD(s, "net.widest", n->widest), WORD(s, "net.rings", n->rings);
    PUT(s, "ring.base", n->ring, R, base), PUT(s, "ring.len", n->ring, R, len), PUT(s, "ring.brush", n->ring, R, brush);
    PUT(s, "ring.start", n->ring, R, start), PUT(s, "ring.world", n->ring, R, world), PUT(s, "ring.first", n->ring, R, first);
    PUT(s, "ring.seg", n->ring, R, seg), PUT(s, "ring.last", n->ring, R, last), PUT(s, "ring.heard", n->ring, R, heard);
    ALL(s, "ring.turns", R, limbs), ALL(s, "turn.limb", nt, turn);
    ALL(s, "ring.waits", R, waits), ALL(s, "ring.spare", R, spare), ALL(s, "ring.roads", R, roads);
    PUT(s, "wait.from", wait, nw, from), PUT(s, "wait.count", wait, nw, count), PUT(s, "wait.next", wait, nw, next);
    PUT(s, "road.into", road, nr, into), PUT(s, "road.out", road, nr, out);
    u32 P = n->nplaces, C = n->ncontacts;
    PUT(s, "place.lying", n->place, P, lying), PUT(s, "place.stray", n->place, P, stray), PUT(s, "place.out", n->place, P, out);
    PUT(s, "place.since", n->place, P, since), PUT(s, "place.wait", n->place, P, wait), PUT(s, "place.road", n->place, P, road);
    PUT(s, "place.roads", n->place, P, roads);
    PUT(s, "contact.ring", n->contact, C, ring), PUT(s, "contact.turn", n->contact, C, turn);
    ALL(s, "contact.passed", n->counting ? C : 0, n->passed), ALL(s, "contact.mark", C, n->mark);
    PUT(s, "wiring.first", wiring, C, first), PUT(s, "wiring.n", wiring, C, n), PUT(s, "wiring.cap", wiring, C, cap);
    PUT(s, "wiring.i", wiring, C, i), PUT(s, "wiring.held", wiring, C, held), WORD(s, "net.framed", n->framed);
    PUT(s, "wiring.deepest", wiring, C, deepest), PUT(s, "wiring.changed", wiring, C, changed), WORD(s, "net.counting", n->counting);
    u32 Q = n->nreach;
    PUT(s, "reach.ring", reach, Q, ring), PUT(s, "reach.at", reach, Q, at), PUT(s, "reach.depth", reach, Q, depth);
    PUT(s, "reach.gap", reach, Q, gap), PUT(s, "reach.noted", reach, Q, noted), PUT(s, "reach.taken", reach, Q, taken);
    PUT(s, "reach.joined", reach, Q, joined);    /* a slot is none between steps */
    PUT(s, "queue.contact", queue, n->inflight, contact), PUT(s, "queue.count", queue, n->inflight, count);
    PUT(s, "pend.contact", n->pend, n->npend, contact), PUT(s, "pend.from", n->pend, n->npend, from), PUT(s, "pend.n", n->pend, n->npend, n);
    PUT(s, "pool.ring", n->pool, n->npool, ring), PUT(s, "pool.at", n->pool, n->npool, at), PUT(s, "pool.count", n->pool, n->npool, count);
    ALL(s, "seen", n->nseen, n->seen);
    u64 octets = store_close(s);
    free(waits), free(roads), free(spare), free(limbs), free(wait), free(road), free(turn), free(queue), free(reach), free(wiring);
    return octets;
}

u64 net_load(Net *n, const char *path) {
    const char *why;
    Store *s = store_open(path, net_crew, &why);
    if (!s) fprintf(stderr, "step: %s: %s\n", path, why), exit(1);
    u32 learn;
    READ(s, "net.learn", learn);
    net_init(n, learn);
    READ(s, "net.frames", n->frames), READ(s, "net.regions", n->regions), READ(s, "net.defer", n->defer), READ(s, "net.segno", n->segno);
    READ(s, "net.piles", n->piles), READ(s, "net.segments", n->segments), READ(s, "net.widest", n->widest), READ(s, "net.rings", n->rings);
    u32 R = fits(store_count(s, "ring.base"), "the rings"), nw = fits(store_count(s, "wait.from"), "the waits");
    u32 nr = fits(store_count(s, "road.into"), "the roads"), nt = fits(store_count(s, "turn.limb"), "a ring's turns");
    u32 *waits = pool(R, sizeof *waits), *roads = pool(R, sizeof *roads), *spare = pool(R, sizeof *spare), *limbs = pool(R, sizeof *limbs);
    Wait *wait = pool(nw, sizeof *wait);
    Road *road = pool(nr, sizeof *road);
    u64 *turn = pool(nt, sizeof *turn);
    n->ring = pool(R, sizeof *n->ring), n->nrings = n->ringcap = R;
    GET(s, "ring.base", n->ring, R, base), GET(s, "ring.len", n->ring, R, len), GET(s, "ring.brush", n->ring, R, brush);
    GET(s, "ring.start", n->ring, R, start), GET(s, "ring.world", n->ring, R, world), GET(s, "ring.first", n->ring, R, first);
    GET(s, "ring.seg", n->ring, R, seg), GET(s, "ring.last", n->ring, R, last), GET(s, "ring.heard", n->ring, R, heard);
    ALL_GET(s, "ring.turns", R, limbs), ALL_GET(s, "turn.limb", nt, turn);
    ALL_GET(s, "ring.waits", R, waits), ALL_GET(s, "ring.spare", R, spare), ALL_GET(s, "ring.roads", R, roads);
    GET(s, "wait.from", wait, nw, from), GET(s, "wait.count", wait, nw, count), GET(s, "wait.next", wait, nw, next);
    GET(s, "road.into", road, nr, into), GET(s, "road.out", road, nr, out);
    for (u32 r = 0, a = 0, b = 0, c = 0; r < R; r++) {
        Ring *g = &n->ring[r];
        if (a + waits[r] > nw || b + roads[r] > nr || c + limbs[r] > nt) fprintf(stderr, "step: %s: a ring's pools pass their tensors\n", path), exit(1);
        g->nwait = g->waitcap = waits[r], g->spare = spare[r], g->nroad = g->roadcap = roads[r];
        g->wait = g->nwait ? memcpy(pool(g->nwait, sizeof *wait), wait + a, (size_t)g->nwait * sizeof *wait) : NULL;
        g->road = g->nroad ? memcpy(pool(g->nroad, sizeof *road), road + b, (size_t)g->nroad * sizeof *road) : NULL;
        g->turns = (Count){limbs[r] ? memcpy(pool(limbs[r], sizeof *turn), turn + c, (size_t)limbs[r] * sizeof *turn) : NULL, limbs[r], limbs[r]};
        a += waits[r], b += roads[r], c += limbs[r];
    }
    u32 P = fits(store_count(s, "place.lying"), "the places"), C = fits(store_count(s, "contact.ring"), "the contacts");
    n->place = pool(P, sizeof *n->place), n->nplaces = n->placecap = P;
    GET(s, "place.lying", n->place, P, lying), GET(s, "place.stray", n->place, P, stray), GET(s, "place.out", n->place, P, out);
    GET(s, "place.since", n->place, P, since), GET(s, "place.wait", n->place, P, wait), GET(s, "place.road", n->place, P, road);
    GET(s, "place.roads", n->place, P, roads);
    n->contact = pool(C, sizeof *n->contact), n->mark = pool(C, sizeof *n->mark);
    n->ncontacts = n->contactcap = n->markcap = C;
    Wiring *wiring = pool(C, sizeof *wiring);
    GET(s, "contact.ring", n->contact, C, ring), GET(s, "contact.turn", n->contact, C, turn);
    ALL_GET(s, "contact.mark", C, n->mark);
    GET(s, "wiring.first", wiring, C, first), GET(s, "wiring.n", wiring, C, n), GET(s, "wiring.cap", wiring, C, cap);
    GET(s, "wiring.i", wiring, C, i), GET(s, "wiring.held", wiring, C, held), READ(s, "net.framed", n->framed);
    GET(s, "wiring.deepest", wiring, C, deepest), GET(s, "wiring.changed", wiring, C, changed), READ(s, "net.counting", n->counting);
    if (n->counting) n->passed = pool(C, sizeof *n->passed), n->passedcap = C, ALL_GET(s, "contact.passed", C, n->passed);
    u32 Q = fits(store_count(s, "reach.ring"), "the reach pool");
    Reach *reach = pool(Q, sizeof *reach);
    GET(s, "reach.ring", reach, Q, ring), GET(s, "reach.at", reach, Q, at), GET(s, "reach.depth", reach, Q, depth);
    GET(s, "reach.gap", reach, Q, gap), GET(s, "reach.noted", reach, Q, noted), GET(s, "reach.taken", reach, Q, taken);
    GET(s, "reach.joined", reach, Q, joined);
    u32 F = fits(store_count(s, "queue.contact"), "the piles in flight");
    n->queuecap = F ? (u32)stdc_bit_ceil(F) : 0, n->head = 0, n->inflight = F;
    n->queue = F ? pool(n->queuecap, sizeof *n->queue) : NULL;
    GET(s, "queue.contact", n->queue, F, contact), GET(s, "queue.count", n->queue, F, count);
    n->npend = n->pendcap = fits(store_count(s, "pend.contact"), "the piles pending"), n->pend = pool(n->npend, sizeof *n->pend);
    GET(s, "pend.contact", n->pend, n->npend, contact), GET(s, "pend.from", n->pend, n->npend, from), GET(s, "pend.n", n->pend, n->npend, n);
    n->npool = n->poolcap = fits(store_count(s, "pool.ring"), "the boundary's landings"), n->pool = pool(n->npool, sizeof *n->pool);
    GET(s, "pool.ring", n->pool, n->npool, ring), GET(s, "pool.at", n->pool, n->npool, at), GET(s, "pool.count", n->pool, n->npool, count);
    n->nseen = n->seencap = fits(store_count(s, "seen"), "the places seen"), n->seen = pool(n->nseen, sizeof *n->seen);
    ALL_GET(s, "seen", n->nseen, n->seen);
    u64 octets = store_end(s);
    net_wired(n, wiring);
    net_packed(n, reach, Q);
    free(waits), free(roads), free(spare), free(limbs), free(wait), free(road), free(turn), free(reach), free(wiring);
    return octets;
}

/* The experimenter's check that a store keeps everything: the network goes to a new store in net_trip and comes back from it. */
void net_round_trip(Net *n) {
    if (!net_trip) return;
    const char *form = "%s/trip-%llu.store";
    size_t length = (size_t)snprintf(NULL, 0, form, net_trip, (unsigned long long)trips) + 1u;
    char *path = pool(length, 1);
    snprintf(path, length, form, net_trip, (unsigned long long)trips++);
    net_store(n, path);
    net_free(n);
    net_load(n, path);
    unlink(path), free(path);
}
