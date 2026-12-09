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
static size_t trips;

#define PUT(s, name, pool, count, field) store_put((s), (name), (count), (pool) ? (const void *)&(pool)[0].field : NULL, sizeof *(pool), sizeof (pool)[0].field)
#define GET(s, name, pool, count, field) store_get((s), (name), (count), (pool) ? (void *)&(pool)[0].field : NULL, sizeof *(pool), sizeof (pool)[0].field)
#define WORD(s, name, x) store_put((s), (name), 1, &(x), sizeof (x), sizeof (x))
#define READ(s, name, x) store_get((s), (name), 1, &(x), sizeof (x), sizeof (x))
#define ALL(s, name, n, p) store_put((s), (name), (n), (p), sizeof *(p), sizeof *(p))   /* n values lying side by side */
#define ALL_GET(s, name, n, p) store_get((s), (name), (n), (p), sizeof *(p), sizeof *(p))

static void *pool(size_t n, size_t size) {
    void *p = calloc(n ? (size_t)n : 1, size);
    if (!p) { fputs("step: out of memory\n", stderr); exit(1); }
    return p;
}

size_t net_store(Net *n, const char *path) {
    const char *why;
    Store *s = store_new(path, n->crew, &why);
    if (!s) fprintf(stderr, "step: %s: %s\n", path, why), exit(1);
    net_home(n);
    size_t R = n->nrings, P = 0, nt = 0;
    size_t nw = 0, nr = 0;
    for (size_t r = 0; r < R; r++) P += n->ring[r].len, nw += n->ring[r].wait.n, nr += n->ring[r].road.n, nt += n->ring[r].turns.n;
    size_t *waits = pool(R, sizeof *waits), *roads = pool(R, sizeof *roads), *spare = pool(R, sizeof *spare);
    size_t *limbs = pool(R, sizeof *limbs);
    Wait *wait = pool(nw, sizeof *wait);
    Road *road = pool(nr, sizeof *road);
    Place *place = pool(P, sizeof *place);
    size_t *turn = pool(nt, sizeof *turn);
    Pile *queue = pool(n->inflight, sizeof *queue);
    for (size_t r = 0, a = 0, b = 0, c = 0, p = 0; r < R; r++) { /* each ring's pools read whole, one after another; room no place
                                                  * holds is nought */
        const Ring *g = &n->ring[r];
        waits[r] = g->wait.n, roads[r] = g->road.n, spare[r] = g->spare, limbs[r] = g->turns.n;
        for (size_t e = 0; e < g->wait.n; e++) wait[a + e] = net_wait(n, r, e);
        for (size_t j = 0; j < g->len; j++) {
            Place x = place[p + j] = net_place(n, r, j);
            for (size_t e = x.road; e < x.road + x.roads; e++) road[b + e] = (Road){field_of(&g->road, e, ROAD_INTO), field_of(&g->road, e, ROAD_OUT)};
        }
        if (g->turns.n) memcpy(turn + c, g->turns.limb, (size_t)g->turns.n * sizeof *turn);
        a += g->wait.n, b += g->road.n, c += g->turns.n, p += g->len;
    }
    Reach *reach = pool(n->nreach, sizeof *reach);    /* the reach pool read whole as each contact holds it; room none holds is nought */
    net_unpacked(n, reach);
    Wiring *wiring = pool(n->ncontacts, sizeof *wiring);
    net_unwired(n, wiring);
    for (size_t j = 0; j < n->inflight; j++) queue[j] = n->queue[in_flight(n, j)];
    size_t C = n->ncontacts, *cf = pool(C, CONTACT_FIELDS * sizeof *cf); /* the contacts' records read whole, field after field */
    for (size_t f = 0; f < CONTACT_FIELDS; f++) for (size_t c = 0; c < C; c++) cf[f * C + c] = field_of(&n->contact, c, f);
    WORD(s, "net.learn", n->learn), WORD(s, "net.frames", n->frames), WORD(s, "net.regions", n->regions);
    WORD(s, "net.defer", n->defer), WORD(s, "net.segno", n->segno), WORD(s, "net.piles", n->piles);
    WORD(s, "net.segments", n->segments), WORD(s, "net.widest", n->widest), WORD(s, "net.rings", n->rings);
    WORD(s, "net.moments", n->moments);
    PUT(s, "ring.len", n->ring, R, len), PUT(s, "ring.brush", n->ring, R, brush);
    PUT(s, "ring.start", n->ring, R, start), PUT(s, "ring.world", n->ring, R, world), PUT(s, "ring.first", n->ring, R, first);
    PUT(s, "ring.seg", n->ring, R, seg), PUT(s, "ring.last", n->ring, R, last), PUT(s, "ring.heard", n->ring, R, heard);
    PUT(s, "ring.open", n->ring, R, open), PUT(s, "ring.most", n->ring, R, most), PUT(s, "ring.most_at", n->ring, R, most_at);
    PUT(s, "ring.left", n->ring, R, left), ALL(s, "ring.turns", R, limbs), ALL(s, "turn.limb", nt, turn);
    ALL(s, "ring.waits", R, waits), ALL(s, "ring.spare", R, spare), ALL(s, "ring.roads", R, roads);
    PUT(s, "wait.from", wait, nw, from), PUT(s, "wait.count", wait, nw, count), PUT(s, "wait.next", wait, nw, next);
    PUT(s, "road.into", road, nr, into), PUT(s, "road.out", road, nr, out);
    PUT(s, "place.lying", place, P, lying), PUT(s, "place.stray", place, P, stray), PUT(s, "place.out", place, P, out);
    PUT(s, "place.since", place, P, since), PUT(s, "place.wait", place, P, wait), PUT(s, "place.road", place, P, road);
    PUT(s, "place.roads", place, P, roads);
    ALL(s, "contact.ring", C, cf + CONTACT_RING * C), ALL(s, "contact.turn", C, cf + CONTACT_TURN * C);
    ALL(s, "contact.passed", n->counting ? C : 0, n->passed), ALL(s, "contact.mark", C, cf + CONTACT_MARK * C);
    PUT(s, "wiring.first", wiring, C, first), PUT(s, "wiring.n", wiring, C, n), PUT(s, "wiring.cap", wiring, C, cap);
    PUT(s, "wiring.i", wiring, C, i), PUT(s, "wiring.held", wiring, C, held), WORD(s, "net.framed", n->framed);
    PUT(s, "wiring.deepest", wiring, C, deepest), PUT(s, "wiring.changed", wiring, C, changed), WORD(s, "net.counting", n->counting);
    size_t Q = n->nreach;
    PUT(s, "reach.ring", reach, Q, ring), PUT(s, "reach.at", reach, Q, at), PUT(s, "reach.depth", reach, Q, depth);
    PUT(s, "reach.gap", reach, Q, gap), PUT(s, "reach.noted", reach, Q, noted), PUT(s, "reach.taken", reach, Q, taken);
    PUT(s, "reach.joined", reach, Q, joined);    /* a slot is none between steps */
    PUT(s, "queue.contact", queue, n->inflight, contact), PUT(s, "queue.count", queue, n->inflight, count);
    PUT(s, "queue.moment", queue, n->inflight, moment);
    PUT(s, "pend.contact", n->pend, n->npend, contact), PUT(s, "pend.from", n->pend, n->npend, from), PUT(s, "pend.n", n->pend, n->npend, n);
    PUT(s, "pool.ring", n->pool, n->npool, ring), PUT(s, "pool.at", n->pool, n->npool, at), PUT(s, "pool.count", n->pool, n->npool, count);
    PUT(s, "seen.ring", n->seen, n->nseen, ring), PUT(s, "seen.at", n->seen, n->nseen, at);
    size_t octets = store_close(s);
    free(waits), free(roads), free(spare), free(limbs), free(wait), free(road), free(place), free(turn), free(queue), free(reach), free(wiring), free(cf);
    return octets;
}

size_t net_load(Net *n, const char *path) {
    const char *why;
    Store *s = store_open(path, net_crew, &why);
    if (!s) fprintf(stderr, "step: %s: %s\n", path, why), exit(1);
    size_t learn;
    READ(s, "net.learn", learn);
    net_init(n, learn);
    READ(s, "net.frames", n->frames), READ(s, "net.regions", n->regions), READ(s, "net.defer", n->defer), READ(s, "net.segno", n->segno);
    READ(s, "net.piles", n->piles), READ(s, "net.segments", n->segments), READ(s, "net.widest", n->widest), READ(s, "net.rings", n->rings);
    READ(s, "net.moments", n->moments);
    size_t R = store_count(s, "ring.len"), nt = store_count(s, "turn.limb");
    size_t nw = store_count(s, "wait.from"), nr = store_count(s, "road.into");
    size_t *waits = pool(R, sizeof *waits), *roads = pool(R, sizeof *roads), *spare = pool(R, sizeof *spare);
    size_t *limbs = pool(R, sizeof *limbs);
    Wait *wait = pool(nw, sizeof *wait);
    Road *road = pool(nr, sizeof *road);
    size_t *turn = pool(nt, sizeof *turn);
    n->ring = pool(R, sizeof *n->ring), n->nrings = n->ringcap = R;
    GET(s, "ring.len", n->ring, R, len), GET(s, "ring.brush", n->ring, R, brush);
    GET(s, "ring.start", n->ring, R, start), GET(s, "ring.world", n->ring, R, world), GET(s, "ring.first", n->ring, R, first);
    GET(s, "ring.seg", n->ring, R, seg), GET(s, "ring.last", n->ring, R, last), GET(s, "ring.heard", n->ring, R, heard);
    GET(s, "ring.open", n->ring, R, open), GET(s, "ring.most", n->ring, R, most), GET(s, "ring.most_at", n->ring, R, most_at);
    GET(s, "ring.left", n->ring, R, left);
    ALL_GET(s, "ring.turns", R, limbs), ALL_GET(s, "turn.limb", nt, turn);
    ALL_GET(s, "ring.waits", R, waits), ALL_GET(s, "ring.spare", R, spare), ALL_GET(s, "ring.roads", R, roads);
    GET(s, "wait.from", wait, nw, from), GET(s, "wait.count", wait, nw, count), GET(s, "wait.next", wait, nw, next);
    GET(s, "road.into", road, nr, into), GET(s, "road.out", road, nr, out);
    size_t P = store_count(s, "place.lying"), C = store_count(s, "contact.ring");
    Place *place = pool(P, sizeof *place);
    GET(s, "place.lying", place, P, lying), GET(s, "place.stray", place, P, stray), GET(s, "place.out", place, P, out);
    GET(s, "place.since", place, P, since), GET(s, "place.wait", place, P, wait), GET(s, "place.road", place, P, road);
    GET(s, "place.roads", place, P, roads);
    for (size_t r = 0, a = 0, b = 0, c = 0, p = 0; r < R; r++) {  /* each ring's records, each field as wide as what it holds */
        Ring *g = &n->ring[r];
        if (a + waits[r] > nw || b + roads[r] > nr || c + limbs[r] > nt || p + g->len > P) fprintf(stderr, "step: %s: a ring's pools pass their tensors\n", path), exit(1);
        g->place = records_of(PLACE_FIELDS, PLACE_NONE), g->wait = records_of(WAIT_FIELDS, WAIT_NONE), g->road = records_of(ROAD_FIELDS, ROAD_NONE);
        records_add(&g->place, g->len), records_add(&g->wait, waits[r]), records_add(&g->road, roads[r]), g->spare = spare[r];
        for (size_t j = 0; j < g->len; j++) {
            Place x = place[p + j];
            size_t v[PLACE_FIELDS] = {x.lying, x.stray, x.out, x.since, x.wait, x.road, x.roads};
            for (size_t f = 0; f < PLACE_FIELDS; f++) field_put(&g->place, j, f, v[f]);
        }
        for (size_t e = 0; e < waits[r]; e++)
            field_put(&g->wait, e, WAIT_FROM, wait[a + e].from), field_put(&g->wait, e, WAIT_COUNT, wait[a + e].count), field_put(&g->wait, e, WAIT_NEXT, wait[a + e].next);
        for (size_t e = 0; e < roads[r]; e++) field_put(&g->road, e, ROAD_INTO, road[b + e].into), field_put(&g->road, e, ROAD_OUT, road[b + e].out);
        g->turns = (Count){limbs[r] ? memcpy(pool(limbs[r], sizeof *turn), turn + c, (size_t)limbs[r] * sizeof *turn) : NULL, limbs[r], limbs[r]};
        a += waits[r], b += roads[r], c += limbs[r], p += g->len;
    }
    size_t *cf = pool(C, CONTACT_FIELDS * sizeof *cf);
    Wiring *wiring = pool(C, sizeof *wiring);
    ALL_GET(s, "contact.ring", C, cf + CONTACT_RING * C), ALL_GET(s, "contact.turn", C, cf + CONTACT_TURN * C), ALL_GET(s, "contact.mark", C, cf + CONTACT_MARK * C);
    records_add(&n->contact, n->ncontacts = C);
    for (size_t f = 0; f < CONTACT_FIELDS; f++) for (size_t c = 0; c < C; c++) field_put(&n->contact, c, f, cf[f * C + c]);
    free(cf);
    GET(s, "wiring.first", wiring, C, first), GET(s, "wiring.n", wiring, C, n), GET(s, "wiring.cap", wiring, C, cap);
    GET(s, "wiring.i", wiring, C, i), GET(s, "wiring.held", wiring, C, held), READ(s, "net.framed", n->framed);
    GET(s, "wiring.deepest", wiring, C, deepest), GET(s, "wiring.changed", wiring, C, changed), READ(s, "net.counting", n->counting);
    if (n->counting) n->passed = pool(C, sizeof *n->passed), n->passedcap = C, ALL_GET(s, "contact.passed", C, n->passed);
    size_t Q = store_count(s, "reach.ring");
    Reach *reach = pool(Q, sizeof *reach);
    GET(s, "reach.ring", reach, Q, ring), GET(s, "reach.at", reach, Q, at), GET(s, "reach.depth", reach, Q, depth);
    GET(s, "reach.gap", reach, Q, gap), GET(s, "reach.noted", reach, Q, noted), GET(s, "reach.taken", reach, Q, taken);
    GET(s, "reach.joined", reach, Q, joined);
    size_t F = store_count(s, "queue.contact");
    n->queuecap = F ? room_past(F) : 0, n->head = 0, n->inflight = F;
    n->queue = F ? pool(n->queuecap, sizeof *n->queue) : NULL;
    GET(s, "queue.contact", n->queue, F, contact), GET(s, "queue.count", n->queue, F, count), GET(s, "queue.moment", n->queue, F, moment);
    n->npend = n->pendcap = store_count(s, "pend.contact"), n->pend = pool(n->npend, sizeof *n->pend);
    GET(s, "pend.contact", n->pend, n->npend, contact), GET(s, "pend.from", n->pend, n->npend, from), GET(s, "pend.n", n->pend, n->npend, n);
    n->npool = n->poolcap = store_count(s, "pool.ring"), n->pool = pool(n->npool, sizeof *n->pool);
    GET(s, "pool.ring", n->pool, n->npool, ring), GET(s, "pool.at", n->pool, n->npool, at), GET(s, "pool.count", n->pool, n->npool, count);
    n->nseen = n->seencap = store_count(s, "seen.ring"), n->seen = pool(n->nseen, sizeof *n->seen);
    GET(s, "seen.ring", n->seen, n->nseen, ring), GET(s, "seen.at", n->seen, n->nseen, at);
    size_t octets = store_end(s);
    net_wired(n, wiring);
    net_packed(n, reach, Q);
    free(waits), free(roads), free(spare), free(limbs), free(wait), free(road), free(place), free(turn), free(reach), free(wiring);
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
