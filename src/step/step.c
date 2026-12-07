/* step.c: the state and the one step (docs/THE_LAW.md). The line numbers in the comments are the law's. */
#include "step.h"

#include <stdio.h>
#include <stdlib.h>
#include <stdbit.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

static void *grow(void *p, u32 *cap, u32 need, size_t size) {
    if (need <= *cap) return p;
    u32 c = *cap ? *cap : 1;
    while (c < need) HELD_ADD(&c, c, c, "a pool");
    p = realloc(p, (size_t)c * size);
    if (!p) { fputs("step: out of memory\n", stderr); exit(1); }
    *cap = c;
    return p;
}

u32 net_regions;
Crew *net_crew;
Card *net_card;

void net_init(Net *n, u32 learn) {
    memset(n, 0, sizeof *n);
    n->learn = learn, n->regions = net_regions || net_card, n->crew = net_crew, n->ncores = crew_size(net_crew), n->card = net_card;
    n->core = calloc(n->ncores, sizeof *n->core);
    if (!n->core) { fputs("step: out of memory\n", stderr); exit(1); }
    for (u32 t = 0; t < n->ncores; t++) n->core[t].turn = NONE;
}

void net_free(Net *n) {
    for (u32 r = 0; r < n->nrings; r++) count_free(&n->ring[r].turns), free(n->ring[r].wait), free(n->ring[r].road);
    for (u32 t = 0; t < n->ncores; t++)
        free(n->core[t].landed), free(n->core[t].from), free(n->core[t].go), free(n->core[t].out), free(n->core[t].born), free(n->core[t].made), free(n->core[t].takes);
    free(n->core); free(n->order); free(n->key); free(n->byte);
    if (n->card) {
        if (n->dwiringcap) card_free(n->card, n->dwiring);
        if (n->dreachcap) card_free(n->card, n->dreach);
        for (u32 i = 0; i < 16; i++)
            if (n->droomcap[i]) card_free(n->card, n->droom[i]);
    }
    free(n->orders);
    free(n->ring); free(n->place); free(n->contact); free(n->wiring); free(n->reach); free(n->queue); free(n->pend); free(n->pool); free(n->seen); free(n->seg); free(n->lpool); free(n->came);
    memset(n, 0, sizeof *n);
}

u32 net_ring(Net *n, u32 len, u32 brush, u32 world) {
    u32 r = n->nrings++;
    n->ring = grow(n->ring, &n->ringcap, n->nrings, sizeof *n->ring);
    n->ring[r] = (Ring){n->nplaces, len, brush, brush, world, NONE, 0, NONE, 0, {0}, NULL, 0, 0, NONE, NULL, 0, 0};
    n->place = grow(n->place, &n->placecap, n->nplaces + len, sizeof *n->place);
    for (u32 j = 0; j < len; j++) n->place[n->nplaces + j] = (Place){0, 0, NONE, 0, NONE, 0, 0};
    HELD_ADD(&n->nplaces, n->nplaces, len, "the places");
    return r;
}

void net_arrivals(Count *a, const Net *n, u32 r) {
    const Ring *g = &n->ring[r];
    Count t = {0};
    Way way;
    count_of(&t, g->len), count_multiply(&t, &t, &g->turns), count_add_small(&t, g->brush);
    count_of(a, g->start), count_difference(a, &way, &t, a);
    count_free(&t);
}

/* Room in the reach pool: `need` more words at its end, the pool's start returned in case it moved. */
static u32 pool_room(Net *n, u32 need) {
    u32 at = n->nreach;
    HELD_ADD(&n->nreach, n->nreach, need, "the reach pool");
    n->reach = grow(n->reach, &n->reachcap, n->nreach, sizeof *n->reach);
    return at;
}

static void told(Net *n, u32 c) { n->contact[c].view = wire_view(&n->wiring[c]); } /* the rings read the wiring as it now is */

u32 net_contact(Net *n, u32 ring, u32 at) {
    u32 c = n->ncontacts++;
    n->contact = grow(n->contact, &n->contactcap, n->ncontacts, sizeof *n->contact);
    n->wiring = grow(n->wiring, &n->wiringcap, n->ncontacts, sizeof *n->wiring);
    n->contact[c] = (Contact){ring, 0, 0, {0, 0}, 0};
    n->wiring[c] = (Wiring){pool_room(n, 1), 0, 1, 0, 0, 0, 0, 0}; /* room for the one place line 6 may give it */
    if (ring != NONE) n->place[n->ring[ring].base + at].out = c;
    return c;
}

/* The keys of n->key put in the order of their upper word, those equal kept in the order they had: a byte at a time from the lowest,
 * each pass counting how many have each byte and moving every key once (a radix sort: no comparing, and nothing drawn). */
static void by_upper(Net *n, u32 m) {
    n->byte = grow(n->byte, &n->bytecap, m, sizeof *n->byte);
    for (u32 shift = 32; shift < 64 && m; shift += 8) {
        u32 at[257] = {0};
        for (u32 j = 0; j < m; j++) at[(n->key[j] >> shift & 255) + 1]++;
        if (at[(n->key[0] >> shift & 255) + 1] == m) continue; /* every key has this byte alike */
        for (u32 d = 0; d < 256; d++) at[d + 1] += at[d];
        for (u32 j = 0; j < m; j++) n->byte[at[n->key[j] >> shift & 255]++] = n->key[j];
        u64 *k = n->key; u32 cap = n->keycap;
        n->key = n->byte, n->keycap = n->bytecap, n->byte = k, n->bytecap = cap;
    }
}

static void order(Net *n, u32 c, u32 kind, u32 a, u32 b, u32 d) { /* a change asked of the wiring on the card, sent at its next phase */
    n->orders = grow(n->orders, &n->orderscap, n->norders + 1, sizeof *n->orders);
    n->orders[n->norders++] = (Order){c, kind, a, b, d};
}

/* Room for m more places: a contact whose room is too small moves its reaches to the pool's end, in room for the power of two at or
 * above as many as it will hold. The processor makes the room wherever the wiring is; on the card the move is an order. */
static Wiring *room(Net *n, u32 c, u32 m) {
    Wiring *k = &n->wiring[c];
    u32 need;
    HELD_ADD(&need, k->n, m, "a contact's places");
    if (need <= k->cap) return k;
    u32 cap = stdc_bit_ceil(need), to;
    if (!cap) refuse("a contact's room");
    to = pool_room(n, cap);
    if (n->away) order(n, c, ORDER_MOVE, to, cap, 0);
    else memcpy(n->reach + to, n->reach + k->first, (size_t)k->n * sizeof *n->reach);
    k->first = to, k->cap = cap;
    return k;
}

static _Thread_local Core *taking;              /* while the cores judge a frame: the core whose contacts are reaching, which keeps
                                                  * what they take to be made in order after (a take makes room in the one pool) */

static void staged(Core *h, u32 c, const u32 *ring, const u32 *at, u32 m) {
    h->takes = grow(h->takes, &h->takescap, h->ntakes + 2 + 2 * m, sizeof *h->takes);
    u32 *e = h->takes + h->ntakes;
    e[0] = c, e[1] = m;
    for (u32 j = 0; j < m; j++) e[2 + j] = ring[j], e[2 + m + j] = at[j];
    h->ntakes += 2 + 2 * m;
}

void net_reach(Net *n, u32 c, u32 ring, u32 at, u32 depth) {
    if (taking && depth == 1) { staged(taking, c, &ring, &at, 1); return; }
    Wiring *k = room(n, c, 1);
    if (n->away) {                               /* the processor keeps the places and the deepest, which the rings read */
        order(n, c, ORDER_REACH, ring, at, depth);
        k->n++, k->deepest = depth > k->deepest ? depth : k->deepest;
    } else wire_reach(k, n->reach + k->first, ring, at, depth);
    told(n, c);
}

void net_take(Net *n, u32 c, const u32 *ring, const u32 *at, u32 m) {
    if (taking) { staged(taking, c, ring, at, m); return; }
    room(n, c, m);
    for (u32 j = 0; j < m; j++) net_reach(n, c, ring[j], at[j], 1);
    if (n->away) order(n, c, ORDER_TOGETHER, m, 0, 0);
    else
        for (u32 j = 0; j < m; j++) n->reach[n->wiring[c].first + n->wiring[c].n - 1 - j].moment = n->wiring[c].moments;
}

static void noted(Net *n, u32 c) {              /* contact c judged once more */
    if (n->away) order(n, c, ORDER_CHANGED, 0, 0, 0);
    else n->wiring[c].changed++;
}

/* The port. The wiring goes to the card whole when a card phase first needs it, and comes home whole when the processor must read
 * it; between, only lists cross: contacts made, orders, piles and where brushes came, and back the landings and the views. */
static u64 card_room(Net *n, u32 i, size_t size) {   /* room i for a phase's operands, its old contents not kept */
    if (size <= n->droomcap[i]) return n->droom[i];
    if (n->droomcap[i]) card_free(n->card, n->droom[i]);
    n->droomcap[i] = stdc_bit_ceil(size);
    return n->droom[i] = card_alloc(n->card, n->droomcap[i]);
}

static u64 card_send(Net *n, u32 i, const void *p, size_t size) {
    u64 at = card_room(n, i, size);
    card_put(n->card, at, p, size);
    return at;
}

static void card_keep(Net *n, u64 *at, u32 *cap, u32 need, size_t size) { /* room kept with its contents */
    if (need <= *cap) return;
    u32 c = stdc_bit_ceil(need);
    u64 to = card_alloc(n->card, (size_t)c * size);
    if (*cap) card_move(n->card, to, *at, (size_t)*cap * size), card_free(n->card, *at);
    *at = to, *cap = c;
}

static void *on_card(u64 at) { return (void *)(uintptr_t)at; } /* an address on the card, as a kernel's operand */

enum { ROOM_CONTACT, ROOM_COUNT, ROOM_LFROM, ROOM_LANDED, ROOM_FROM, ROOM_LN, ROOM_CFROM, ROOM_CN, ROOM_CAME, ROOM_AFTER,
       ROOM_JUDGED, ROOM_ORDER, ROOM_GROUP, ROOM_OFROM, ROOM_SEEN, ROOM_VIEW };

static void launch(Net *n, const char *kernel, u32 lanes, void *operands) {
    void *args[] = {operands};
    if (lanes) card_launch(n->card, kernel, (lanes + 127) / 128, 128, args);
}

/* What the card holds is brought up to date: contacts made since, room in the pool, and the orders, each contact's in order. */
static void card_flush(Net *n) {
    card_keep(n, &n->dwiring, &n->dwiringcap, n->ncontacts, sizeof *n->wiring);
    card_keep(n, &n->dreach, &n->dreachcap, n->nreach, sizeof *n->reach);
    card_put(n->card, n->dwiring + (u64)n->sent * sizeof *n->wiring, n->wiring + n->sent, (size_t)(n->ncontacts - n->sent) * sizeof *n->wiring);
    n->sent = n->ncontacts;
    if (!n->norders) return;
    u32 m = n->norders, groups = 0;
    n->key = grow(n->key, &n->keycap, m, sizeof *n->key);
    for (u32 j = 0; j < m; j++) n->key[j] = (u64)n->orders[j].contact << 32 | j;
    by_upper(n, m);
    Order *sorted = malloc((size_t)m * sizeof *sorted);
    u32 *group = malloc((size_t)m * sizeof *group), *from = malloc((size_t)(m + 1) * sizeof *from);
    if (!sorted || !group || !from) { fputs("step: out of memory\n", stderr); exit(1); }
    for (u32 j = 0; j < m; j++) {
        sorted[j] = n->orders[(u32)n->key[j]];
        if (!j || sorted[j].contact != sorted[j - 1].contact) group[groups] = sorted[j].contact, from[groups++] = j;
    }
    from[groups] = m;
    Orders o = {on_card(n->dwiring), on_card(n->dreach), on_card(card_send(n, ROOM_ORDER, sorted, (size_t)m * sizeof *sorted)),
                on_card(card_send(n, ROOM_GROUP, group, (size_t)groups * sizeof *group)),
                on_card(card_send(n, ROOM_OFROM, from, (size_t)(groups + 1) * sizeof *from)), groups};
    launch(n, "step_orders", groups, &o);
    card_wait(n->card);
    free(sorted), free(group), free(from);
    n->norders = 0;
}

static void card_away(Net *n) {                 /* the wiring to the card, whole if it was here */
    if (!n->away) {
        card_keep(n, &n->dwiring, &n->dwiringcap, n->ncontacts, sizeof *n->wiring);
        card_keep(n, &n->dreach, &n->dreachcap, n->nreach, sizeof *n->reach);
        card_put(n->card, n->dwiring, n->wiring, (size_t)n->ncontacts * sizeof *n->wiring);
        card_put(n->card, n->dreach, n->reach, (size_t)n->nreach * sizeof *n->reach);
        n->sent = n->ncontacts, n->away = 1;
    }
    card_flush(n);
}

void net_home(Net *n) {
    if (!n->away) return;
    card_flush(n);
    card_get(n->card, n->wiring, n->dwiring, (size_t)n->ncontacts * sizeof *n->wiring);
    card_get(n->card, n->reach, n->dreach, (size_t)n->nreach * sizeof *n->reach);
    n->away = 0;
}

Reach *net_reaches(Net *n, u32 c) {
    net_home(n);
    return n->reach + n->wiring[c].first;
}

static Place *place(Net *n, u32 r, u32 at) { return &n->place[n->ring[r].base + at]; }

/* Counts that came by contact c land on x, a place of ring g, and wait there, kept by c. A wait is put first on the place's list,
 * or joins the first if it came by the same contact; the list is put in its contacts' order, one wait a contact, when it is read. */
static void wait_on(Ring *g, Place *x, u32 c, u32 k) {
    u32 w = x->wait;
    if (w != NONE && g->wait[w].from == c) { HELD_ADD(&g->wait[w].count, g->wait[w].count, k, "a waiting pile"); return; }
    u32 e = g->spare;
    if (e != NONE) g->spare = g->wait[e].next;
    else g->wait = grow(g->wait, &g->waitcap, g->nwait + 1, sizeof *g->wait), e = g->nwait++;
    g->wait[e] = (Wait){c, k, w};
    x->wait = e;
}

static u32 merged(Wait *w, u32 a, u32 b) {      /* two lists in their contacts' order, as one */
    u32 head = NONE, *tail = &head;
    while (a != NONE && b != NONE)
        if (w[b].from < w[a].from) *tail = b, tail = &w[b].next, b = w[b].next;
        else *tail = a, tail = &w[a].next, a = w[a].next;
    *tail = a != NONE ? a : b;
    return head;
}

/* The waits on x in their contacts' order, those of one contact joined: a merge sort of the list, its runs kept in bins by length. */
static void settle(Ring *g, Place *x) {
    u32 bin[33], top = 0, e = x->wait;
    while (e != NONE && g->wait[e].next != NONE && g->wait[g->wait[e].next].from >= g->wait[e].from) e = g->wait[e].next;
    if (e == NONE || g->wait[e].next == NONE) goto join;    /* already in order */
    for (e = x->wait; e != NONE;) {
        u32 run = e, i = 0;
        e = g->wait[e].next, g->wait[run].next = NONE;
        for (; i < top && bin[i] != NONE; i++) run = merged(g->wait, run, bin[i]), bin[i] = NONE;
        if (i == top) top++;
        bin[i] = run;
    }
    x->wait = NONE;
    for (u32 i = 0; i < top; i++)
        if (bin[i] != NONE) x->wait = merged(g->wait, x->wait, bin[i]);
join:
    for (e = x->wait; e != NONE && g->wait[e].next != NONE;) {
        u32 f = g->wait[e].next;
        if (g->wait[f].from != g->wait[e].from) { e = f; continue; }
        HELD_ADD(&g->wait[e].count, g->wait[e].count, g->wait[f].count, "a waiting pile");
        g->wait[e].next = g->wait[f].next, g->wait[f].next = g->spare, g->spare = f;
    }
}

void net_settle(Net *n, u32 r, u32 at) { settle(&n->ring[r], place(n, r, at)); }

u32 net_waiting(const Net *n, u32 r, u32 at) {
    const Ring *g = &n->ring[r];
    const Place *x = &n->place[g->base + at];
    u32 k = x->stray;
    for (u32 w = x->wait; w != NONE; w = g->wait[w].next) HELD_ADD(&k, k, g->wait[w].count, "the counts on a place");
    return k;
}

void net_clear(Net *n, u32 r, u32 at) {         /* the place's waits go back to its ring's pool */
    Ring *g = &n->ring[r];
    Place *x = place(n, r, at);
    if (x->wait == NONE) return;
    u32 w = x->wait;
    while (g->wait[w].next != NONE) w = g->wait[w].next;
    g->wait[w].next = g->spare;
    g->spare = x->wait;
    x->wait = NONE;
}

u32 net_next(Net *n, u32 c) { Reach *R = net_reaches(n, c); return wire_next(&n->wiring[c], R); }

static int now_waits(const Net *n, u32 r) { return !n->defer || (n->defer == 1 && n->ring[r].world); } /* else at its turn */

/* Line 1 (wiring.h), into the core's room. */
static u32 deal(Net *n, Core *h, u32 c, u32 k) {
    const Wiring *t = &n->wiring[c];
    h->landed = grow(h->landed, &h->landedcap, t->n, sizeof *h->landed);
    h->from = grow(h->from, &h->fromcap, t->n, sizeof *h->from);
    return h->nlanded = wire_deal(&n->wiring[c], n->reach + t->first, k, h->landed, h->from);
}

u32 net_deal(Net *n, u32 c, u32 k) {        /* dealt, the counts wait where they landed (those not deferred to their turn) */
    net_home(n);
    u32 nl = deal(n, n->core, c, k);
    for (u32 e = 0; e < nl; e++) {
        Landing l = n->core->landed[e];
        if (now_waits(n, l.ring)) wait_on(&n->ring[l.ring], place(n, l.ring, l.at), c, l.count);
    }
    return nl;
}

/* Line 2. The brush moves one place on; a full turn goes to the ring's winding. Its time, its arrivals, is the two together. */
u32 net_come(Net *n, u32 r) {
    Ring *g = &n->ring[r];
    return g->brush = ring_on(g->brush, g->len, &g->turns);
}

static void push(Net *n, u32 c, u32 k) {
    if (n->inflight == n->queuecap) {
        u32 old = n->queuecap;
        Pile *q = malloc((size_t)(old ? 2 * old : 16) * sizeof *q);
        if (!q) { fputs("step: out of memory\n", stderr); exit(1); }
        for (u32 j = 0; j < n->inflight; j++) q[j] = n->queue[(n->head + j) % old];
        free(n->queue);
        n->queue = q; n->head = 0; n->queuecap = old ? 2 * old : 16;
    }
    n->queue[(n->head + n->inflight++) % n->queuecap] = (Pile){c, k};
}

static void pend_none(Net *n, u32 c) {          /* a contact that reaches where the world next sets the brush (line 6) */
    n->pend = grow(n->pend, &n->pendcap, n->npend + 1, sizeof *n->pend);
    n->pend[n->npend++] = (Pending){c, n->npool, 0};
}

/* A road's contact as a meet reads it. Under regions, a contact dealing in the segment is read as it stood at the meeting pile's
 * turn: after its own judging if its pile came earlier, as judged so far if it is the same pile, and before the segment if later. */
static View look(const Net *n, const Core *h, u32 o) {
    const Contact *k = &n->contact[o];
    if (h->turn == NONE || k->seg != n->segno || !n->seg[k->turn].cn) return k->view;
    return k->turn < h->turn ? n->seg[k->turn].judged : k->turn == h->turn ? n->came[h->now].after : n->seg[k->turn].before;
}

static int by_depth(const void *p, const void *q) {
    const Going *a = p, *b = q;
    return a->deepest != b->deepest ? (a->deepest < b->deepest) - (a->deepest > b->deepest) : (a->contact > b->contact) - (a->contact < b->contact);
}

/* The first of a place's roads from e on that came in by a contact numbered `from` or later: by halving, the roads in their order. */
static u32 past(const Road *road, u32 e, u32 n, u32 from) {
    while (e < n) {
        u32 mid = e + (n - e) / 2;
        if (road[mid].into < from) e = mid + 1;
        else n = mid;
    }
    return e;
}

/* The roads a meet made join the place's, all in their contacts' order. A place's roads lie together among its ring's with room for
 * the power of two at or above their number; when that is passed they move, together, to the end. */
static void put_roads(Ring *g, Place *x, const Road *made, u32 m) {
    if (!m) return;
    u32 have = x->roads, room = have ? stdc_bit_ceil(have) : 0, all = have + m, to = x->road;
    if (all > room) {
        to = g->nroad;
        g->road = grow(g->road, &g->roadcap, g->nroad + stdc_bit_ceil(all), sizeof *g->road);
        g->nroad += stdc_bit_ceil(all);
    }
    const Road *old = have ? g->road + x->road : NULL;
    Road *d = g->road + to;
    for (u32 a = have, b = m, z = all; b;)      /* from the back, so the roads can merge where they lie */
        d[--z] = a && old[a - 1].into > made[b - 1].into ? old[--a] : made[--b];
    if (to != x->road)
        for (u32 a = 0; a < have && old[a].into < made[0].into; a++) d[a] = old[a];
    x->road = to, x->roads = all;
}

/* Lines 3 and 4. Whatever lies where the brush arrives has met it, landed now or waited. The counts of each road go on by the
 * place's road for it; counts that came by no road, or by one with no way on from here, go by the place's plain road, or stay on a
 * rest. The piles leave the deepest road first, then in the order the roads were made. With `born` (the boundary while listening)
 * a road with no way on reaches where the world next sets the brush: line 6. */
static void meet(Net *n, Core *h, u32 r, u32 at, u32 born) {
    Place *x = place(n, r, at);
    Ring *g = &n->ring[r];
    if (!x->lying && !x->stray && x->wait == NONE) return;
    settle(g, x);
    const Road *road = x->roads ? g->road + x->road : NULL; /* the waits and the roads both in their contacts' order: one walk */
    u32 plain, ng = 0, e = 0;
    h->nmade = 0;
    HELD_ADD(&plain, x->lying, x->stray, "a plain pile");
    x->lying = x->stray = 0;
    for (u32 w = x->wait; w != NONE; w = g->wait[w].next) {
        u32 k = g->wait[w].count, from = g->wait[w].from, o = NONE;
        if (!k) continue;
        e = past(road, e, x->roads, from);
        if (e < x->roads && road[e].into == from) o = road[e].out;
        View v = o != NONE ? look(n, h, o) : (View){0, 0};
        if (v.places) {
            h->go = grow(h->go, &h->gocap, ng + 2, sizeof *h->go);
            h->go[ng++] = (Going){o, k, v.deepest};
            continue;
        }
        HELD_ADD(&plain, plain, k, "a plain pile");
        if (!born) continue;
        u32 made = o == NONE;                    /* a road for these counts, its contact made now or, kept, in order later */
        if (made && !h->keep) o = net_contact(n, NONE, 0), n->contact[o].ring = r;
        if (made) h->made = grow(h->made, &h->madecap, h->nmade + 1, sizeof *h->made), h->made[h->nmade++] = (Road){from, o};
        if (h->keep) {
            h->born = grow(h->born, &h->borncap, h->nborn + 4, sizeof *h->born);
            u32 *b = h->born + h->nborn;
            b[0] = h->key, b[1] = r, b[2] = made ? at : NONE, b[3] = made ? from : o, h->nborn += 4;
            continue;
        }
        pend_none(n, o);
    }
    put_roads(g, x, h->made, h->nmade);
    net_clear(n, r, at);
    h->go = grow(h->go, &h->gocap, ng + 1, sizeof *h->go);
    View v = x->out != NONE ? look(n, h, x->out) : (View){0, 0};
    if (plain && !v.places) x->lying = plain;
    else if (plain) h->go[ng++] = (Going){x->out, plain, v.deepest};
    qsort(h->go, ng, sizeof *h->go, by_depth);   /* the deepest road first, then the order the roads were made */
    for (u32 j = 0; j < ng; j++) {               /* a road leaves this place alone, so its count is the meet's to add */
        Contact *o = &n->contact[h->go[j].contact];
        HELD_ADD(&o->passed, o->passed, h->go[j].count, "the counts a road passed");
        if (h->keep) {                           /* a split meet: the pile joins the queue in order when every part has met */
            h->out = grow(h->out, &h->outcap, h->nout + 1, sizeof *h->out);
            h->out[h->nout++] = (Leaving){h->go[j].contact, h->go[j].count, h->key, r, j};
        } else push(n, h->go[j].contact, h->go[j].count);
    }
}

void net_meet(Net *n, u32 r, u32 at) { meet(n, n->core, r, at, 0); }

/* Line 5, for the one contact c whose counts landed at l when the brush of ring r came to `at` (wiring.h). */
void net_wear(Net *n, u32 c, const Landing *l, u32 nl, u32 r, u32 at) {
    if (!n->learn) return;
    const Ring *g = &n->ring[r];
    Reach *R = net_reaches(n, c);
    wire_wear(&n->wiring[c], R, l, nl, r, g->len, g->world, at);
    told(n, c);
}

/* Lines 5 and 6. */
void net_judge(Net *n, u32 c, const Landing *l, u32 nl, u32 r, u32 at) {
    if (!n->learn) return;
    const Ring *g = &n->ring[r];
    Reach *R = net_reaches(n, c);
    wire_judge(&n->wiring[c], R, l, nl, r, g->len, g->world, at);
    told(n, c);
}

/* At the boundary a count that landed where the world did not come has lost its road: it waits there as a plain count. With r
 * NONE, on every ring the world set in the frame just heard, where its brush stands. */
static void lose_way(Net *n, u32 r, u32 at) {
    for (u32 j = 0; j < n->npend; j++)
        for (u32 e = n->pend[j].from; e < n->pend[j].from + n->pend[j].n; e++) {
            const Ring *g = &n->ring[n->pool[e].ring];
            if (r == NONE ? g->heard != n->frames || n->pool[e].at == g->brush : n->pool[e].ring != r || n->pool[e].at == at) continue;
            Place *x = place(n, n->pool[e].ring, n->pool[e].at);
            Wait *pool = n->ring[n->pool[e].ring].wait;
            u32 left = n->pool[e].count;
            for (u32 w = x->wait; w != NONE && left; w = pool[w].next)
                if (pool[w].from == n->pend[j].contact) {
                    u32 k = left < pool[w].count ? left : pool[w].count;
                    pool[w].count -= k, left -= k;
                    HELD_ADD(&x->stray, x->stray, k, "a stray pile");
                }
        }
}

static void pend(Net *n, u32 c, const Landing *landed, u32 nl) {
    u32 cnt = 0;
    for (u32 e = 0; e < nl; e++) cnt += n->ring[landed[e].ring].world;
    n->pend = grow(n->pend, &n->pendcap, n->npend + 1, sizeof *n->pend);
    n->pool = grow(n->pool, &n->poolcap, n->npool + cnt, sizeof *n->pool);
    n->pend[n->npend++] = (Pending){c, n->npool, cnt};
    for (u32 e = 0; e < nl; e++) {
        Landing l = landed[e];
        if (!n->ring[l.ring].world) continue;
        n->pool[n->npool++] = l;
        if (n->ring[l.ring].first == NONE) n->ring[l.ring].first = l.at;   /* the first of her counts to land there */
        Place *x = place(n, l.ring, l.at);
        if (!x->since) n->seen = grow(n->seen, &n->seencap, n->nseen + 1, sizeof *n->seen), n->seen[n->nseen++] = (u32)(x - n->place);
        HELD_ADD(&x->since, x->since, l.count, "the counts landed on a place");
    }
}

void net_pend(Net *n, u32 c) { pend(n, c, n->core->landed, n->core->nlanded); }

static void fresh(Net *n) {     /* the world sets the boundary or lets it go: what her counts did there since is forgotten */
    for (u32 s = 0; s < n->nseen; s++) n->place[n->seen[s]].since = 0;
    for (u32 r = 0; r < n->nrings && n->nseen; r++) n->ring[r].first = NONE;
    n->nseen = 0;
}

void net_world_sets(Net *n, u32 r, u32 at) {
    n->ring[r].brush = at;
    lose_way(n, r, at);
    for (u32 j = 0; j < n->npend; j++) net_judge(n, n->pend[j].contact, n->pool + n->pend[j].from, n->pend[j].n, r, at);
    n->npend = n->npool = 0;
}

static Pile pop(Net *n) {
    Pile p = n->queue[n->head];
    n->head = (n->head + 1) % n->queuecap;
    n->inflight--;
    return p;
}

static u32 next_ring(const Landing *l, u32 nl, u32 from) {  /* the first inner ring from `from` that a pile landed on */
    u32 r = NONE;
    for (u32 e = 0; e < nl; e++)
        if (l[e].ring >= from && l[e].ring < r) r = l[e].ring;
    return r;
}

/* The same step, its piles taken a segment at a time (reference/derive.py regions): the longest run from the front of the queue in
 * which no contact comes twice. Each contact deals alone, its counts waiting for its pile's turn on each ring; the boundary takes
 * its landings in the order the piles left; each ring moves its brush once for each pile that came, in that order; each contact is
 * judged alone; and each ring meets its piles in that order, a road's contact read as it stood at that pile's turn. The piles the
 * meets send on join the queue in the order the queue would have taken them. Each phase is split over the network's cores: by
 * contact, by ring, by contact, by ring; the boundary and the brushes are taken in order by core 0. */
static void deal_part(void *ctx, u32 t, u32 from, u32 to) {
    Net *n = ctx;
    for (u32 j = from; j < to; j++) {
        Turn *s = &n->seg[j];
        s->ln = deal(n, &n->core[t], s->pile.contact, s->pile.count);
        if (s->ln) memcpy(n->lpool + s->lfrom, n->core[t].landed, (size_t)s->ln * sizeof *n->lpool);
    }
}

static void boundary_part(void *ctx, u32 t, u32 from, u32 to) { /* core t takes the boundary rings numbered t, t + cores, ... */
    Net *n = ctx;
    (void)from, (void)to;
    for (u32 j = 0; j < n->nseg; j++)
        for (u32 e = n->seg[j].lfrom; e < n->seg[j].lfrom + n->seg[j].ln; e++) {
            Landing l = n->lpool[e];
            if (n->ring[l.ring].world && l.ring % n->ncores == t) wait_on(&n->ring[l.ring], place(n, l.ring, l.at), n->seg[j].pile.contact, l.count);
        }
}

static void judge_part(void *ctx, u32 t, u32 from, u32 to) {
    Net *n = ctx;
    (void)t;
    for (u32 j = from; j < to; j++) {
        Turn *s = &n->seg[j];
        if (!s->cn) continue;                       /* a contact judged nowhere stays as it is */
        for (u32 e = s->cfrom; e < s->cfrom + s->cn; e++) {
            net_judge(n, s->pile.contact, n->lpool + s->lfrom, s->ln, n->came[e].ring, n->came[e].at);
            n->came[e].after = wire_view(&n->wiring[s->pile.contact]);
        }
        s->judged = wire_view(&n->wiring[s->pile.contact]);
    }
}

static void meet_part(void *ctx, u32 t, u32 from, u32 to) {   /* the rings order[from..to), each its piles in order */
    Net *n = ctx;
    Core *h = &n->core[t];
    for (u32 q = from; q < to; q++)
        for (u32 e = n->order[q]; e != NONE; e = n->came[e].next) {
            const Turn *s = &n->seg[n->came[e].turn];
            for (u32 i = s->lfrom; i < s->lfrom + s->ln; i++)
                if (n->lpool[i].ring == n->came[e].ring)
                    wait_on(&n->ring[n->came[e].ring], place(n, n->came[e].ring, n->lpool[i].at), s->pile.contact, n->lpool[i].count);
            h->turn = h->key = n->came[e].turn, h->now = e, h->keep = 1;
            meet(n, h, n->came[e].ring, n->came[e].at, 0);
        }
    h->turn = NONE, h->keep = 0;
}

static int by_turn(const void *p, const void *q) {
    const Leaving *a = p, *b = q;
    if (a->turn != b->turn) return (a->turn > b->turn) - (a->turn < b->turn);
    if (a->ring != b->ring) return (a->ring > b->ring) - (a->ring < b->ring);
    return (a->order > b->order) - (a->order < b->order);
}

const char *const net_phase[NET_PHASES] = {"queue", "deal", "boundary", "pend", "judge", "meet", "leave",
                                           "lose", "group", "wear", "reach", "frame_meet", "commit"};

static u64 clock_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (u64)t.tv_sec * 1000000000u + (u64)t.tv_nsec;
}

static void spent(Net *n, u32 phase, u64 *since) {  /* the time since `since` goes to the phase; `since` becomes now */
    u64 now = clock_ns();
    n->spent[phase] += now - *since, *since = now;
}

/* Line 1 on the card: each pile of the segment on a lane; its landings come back where the processor would have put them. */
static void card_deals(Net *n, u32 S, u32 nl) {
    card_away(n);
    u32 *a = malloc((size_t)3 * S * sizeof *a);
    if (!a) { fputs("step: out of memory\n", stderr); exit(1); }
    for (u32 j = 0; j < S; j++) a[j] = n->seg[j].pile.contact, a[S + j] = n->seg[j].pile.count, a[2 * S + j] = n->seg[j].lfrom;
    Deals d = {on_card(n->dwiring), on_card(n->dreach), on_card(card_send(n, ROOM_CONTACT, a, (size_t)S * sizeof *a)),
               on_card(card_send(n, ROOM_COUNT, a + S, (size_t)S * sizeof *a)),
               on_card(card_send(n, ROOM_LFROM, a + 2 * S, (size_t)S * sizeof *a)),
               on_card(card_room(n, ROOM_LANDED, (size_t)nl * sizeof *n->lpool)), on_card(card_room(n, ROOM_FROM, (size_t)nl * sizeof *a)),
               on_card(card_room(n, ROOM_LN, (size_t)S * sizeof *a)), S};
    launch(n, "step_deals", S, &d);
    card_wait(n->card);
    card_get(n->card, a, n->droom[ROOM_LN], (size_t)S * sizeof *a);
    card_get(n->card, n->lpool, n->droom[ROOM_LANDED], (size_t)nl * sizeof *n->lpool);
    for (u32 j = 0; j < S; j++) n->seg[j].ln = a[j];
    free(a);
}

static void heard_view(Net *n, u32 c, View v) {  /* the card's view of contact c, which the rings read and the processor's room keeps */
    n->contact[c].view = v;
    n->wiring[c].n = v.places, n->wiring[c].deepest = v.deepest;
}

/* Lines 5 and 6 on the card: each pile's contact judged where its rings' brushes came, in order, on its own lane; the landings and
 * the piles are those the deal left there. */
static void card_judges(Net *n, u32 S) {
    u32 *a = malloc((size_t)2 * S * sizeof *a);
    Brush *b = malloc((size_t)(n->nc + 1) * sizeof *b);
    View *v = malloc((size_t)(n->nc + S + 1) * sizeof *v);
    if (!a || !b || !v) { fputs("step: out of memory\n", stderr); exit(1); }
    for (u32 j = 0; j < S; j++) a[j] = n->seg[j].cfrom, a[S + j] = n->seg[j].cn;
    for (u32 e = 0; e < n->nc; e++) {
        const Ring *g = &n->ring[n->came[e].ring];
        b[e] = (Brush){n->came[e].ring, n->came[e].at, g->len, g->world};
    }
    Judges j = {on_card(n->dwiring), on_card(n->dreach), on_card(n->droom[ROOM_CONTACT]), on_card(n->droom[ROOM_LFROM]),
                on_card(n->droom[ROOM_LN]), on_card(card_send(n, ROOM_CFROM, a, (size_t)S * sizeof *a)),
                on_card(card_send(n, ROOM_CN, a + S, (size_t)S * sizeof *a)), on_card(n->droom[ROOM_LANDED]),
                on_card(card_send(n, ROOM_CAME, b, (size_t)n->nc * sizeof *b)), on_card(card_room(n, ROOM_AFTER, (size_t)n->nc * sizeof *v)),
                on_card(card_room(n, ROOM_JUDGED, (size_t)S * sizeof *v)), S, n->learn};
    launch(n, "step_judges", S, &j);
    card_wait(n->card);
    card_get(n->card, v, n->droom[ROOM_AFTER], (size_t)n->nc * sizeof *v);
    card_get(n->card, v + n->nc, n->droom[ROOM_JUDGED], (size_t)S * sizeof *v);
    for (u32 e = 0; e < n->nc; e++) n->came[e].after = v[e];
    for (u32 i = 0; i < S; i++)
        if (n->seg[i].cn) n->seg[i].judged = v[n->nc + i], heard_view(n, n->seg[i].pile.contact, v[n->nc + i]);
    free(a), free(b), free(v);
}

static void run_regions(Net *n) {
    while (n->inflight) {
        u32 S = 0, nl = 0, nrings = 0;
        u64 t = clock_ns();
        HELD_ADD(&n->segno, n->segno, 1u, "the segments");
        while (n->inflight && n->contact[n->queue[n->head].contact].seg != n->segno) {
            n->seg = grow(n->seg, &n->segcap, S + 1, sizeof *n->seg);
            Turn *s = &n->seg[S];
            s->pile = pop(n);
            n->contact[s->pile.contact].seg = n->segno, n->contact[s->pile.contact].turn = S;
            s->lfrom = nl;                          /* room for a landing on each place it reaches */
            HELD_ADD(&nl, nl, n->wiring[s->pile.contact].n, "a segment's landings");
            S++;
        }
        n->nseg = S;
        n->lpool = grow(n->lpool, &n->lpoolcap, nl, sizeof *n->lpool);
        n->defer = 2;
        spent(n, NET_QUEUE, &t);
        if (n->card) card_deals(n, S, nl);
        else crew_run(n->crew, S, deal_part, n);    /* line 1, each contact on its own */
        spent(n, NET_DEAL, &t);
        n->defer = 0;
        n->widest = S > n->widest ? S : n->widest;
        n->segments++, n->piles += S;
        crew_run(n->crew, n->ncores, boundary_part, n); /* her counts wait on the boundary, ring by ring */
        spent(n, NET_BOUNDARY, &t);
        n->nc = 0;
        for (u32 j = 0; j < S; j++) {               /* the boundary's landings pend in the order the piles left */
            Turn *s = &n->seg[j];
            const Landing *l = n->lpool + s->lfrom;
            u32 world = 0;
            for (u32 e = 0; e < s->ln; e++) world |= n->ring[l[e].ring].world;
            if (world) pend(n, s->pile.contact, l, s->ln);
            s->cfrom = n->nc, s->cn = 0;            /* line 2, each ring one place on for each pile that came, in that order */
            for (u32 r = next_ring(l, s->ln, 0); r != NONE; r = next_ring(l, s->ln, r + 1)) {
                if (n->ring[r].world) continue;
                n->came = grow(n->came, &n->camecap, n->nc + 1, sizeof *n->came);
                n->came[n->nc] = (Came){r, net_come(n, r), {0, 0}, j, NONE};
                if (n->ring[r].seg != n->segno) {   /* the first pile to come to the ring this segment */
                    n->ring[r].seg = n->segno, n->ring[r].last = n->nc;
                    n->order = grow(n->order, &n->ordercap, nrings + 1, sizeof *n->order);
                    n->order[nrings++] = n->nc;
                } else n->came[n->ring[r].last].next = n->nc, n->ring[r].last = n->nc;
                n->nc++, s->cn++;
            }
            if (s->cn) s->before = n->contact[s->pile.contact].view;
        }
        n->rings += nrings;
        spent(n, NET_PEND, &t);
        if (n->card) card_judges(n, S);
        else crew_run(n->crew, S, judge_part, n);   /* lines 5 and 6, each contact on its own, its rings in order */
        spent(n, NET_JUDGE, &t);
        crew_run(n->crew, nrings, meet_part, n);    /* lines 3 and 4, each ring on its own, its piles in order */
        spent(n, NET_MEET, &t);
        u32 nout = 0;
        for (u32 t = 0; t < n->ncores; t++) nout += n->core[t].nout;
        if (!nout) continue;
        Leaving *all = n->core[0].out;
        if (n->ncores > 1) {
            n->core[0].out = grow(n->core[0].out, &n->core[0].outcap, nout, sizeof *n->core[0].out);
            all = n->core[0].out;
            for (u32 t = 1, m = n->core[0].nout; t < n->ncores; m += n->core[t].nout, n->core[t].nout = 0, t++)
                if (n->core[t].nout) memcpy(all + m, n->core[t].out, (size_t)n->core[t].nout * sizeof *all);
            qsort(all, nout, sizeof *all, by_turn);
        }
        for (u32 j = 0; j < nout; j++) push(n, all[j].contact, all[j].count);
        n->core[0].nout = 0;
        spent(n, NET_LEAVE, &t);
    }
}

/* The step, for each pile in flight in the order it left. The rings a pile lands on are taken in the order they were made; a
 * landing on the boundary waits for the world's brush. */
void net_run(Net *n) {
    if (n->regions) { run_regions(n); return; }
    while (n->inflight) {
        Pile p = n->queue[n->head];
        n->head = (n->head + 1) % n->queuecap;
        n->inflight--;
        u32 nl = net_deal(n, p.contact, p.count), world = 0;
        const Landing *l = n->core->landed;
        HELD_ADD(&n->piles, n->piles, 1u, "the piles dealt");
        for (u32 e = 0; e < nl; e++) world |= n->ring[l[e].ring].world;
        if (world) net_pend(n, p.contact);
        for (u32 from = 0;;) {
            u32 r = NONE;
            for (u32 e = 0; e < nl; e++)
                if (l[e].ring >= from && l[e].ring < r) r = l[e].ring;
            if (r == NONE) break;
            from = r + 1;
            if (n->ring[r].world) continue;
            u32 at = net_come(n, r);
            net_judge(n, p.contact, l, nl, r, at);
            net_meet(n, r, at);
        }
    }
}

void net_send(Net *n, u32 c, u32 k) { push(n, c, k); net_run(n); }

/* Listening. The world sets the boundary's brush on a symbol, which judges the landings that waited for it, and one new count
 * enters there. What waited on the symbol meets it and goes on with it, each road by its own. A road with no way on from the
 * symbol, and a symbol whose plain road reaches nothing, reach where the world next sets the brush: line 6. */
void net_hear(Net *n, u32 r, u32 at) {
    net_world_sets(n, r, at);
    fresh(n);
    HELD_ADD(&place(n, r, at)->lying, place(n, r, at)->lying, 1u, "a pile lying on a place");
    meet(n, n->core, r, at, n->learn);
    u32 c = place(n, r, at)->out;
    if (n->learn && (c == NONE || n->wiring[c].n == 0)) pend_none(n, c == NONE ? net_contact(n, r, at) : c);
    net_run(n);
}

/* Writing. The world lets the brush go. The first of her counts to land sets it, and that symbol goes on as a heard symbol does,
 * without a new count. Nothing at the boundary is judged. She stops at a symbol whose pile stays. */
u32 net_write(Net *n, u32 r, u32 *out, u32 most) {
    u32 w = 0;
    while (w < most && n->ring[r].first != NONE) {
        u32 at = n->ring[r].first;
        lose_way(n, r, at);
        fresh(n);
        n->npend = n->npool = 0;
        n->ring[r].brush = at;
        out[w++] = at;
        net_meet(n, r, at);
        net_run(n);
    }
    n->npend = n->npool = 0;
    return w;
}

/* A wide boundary. The world sets every ring of r at once: each landing that waited is judged on its own ring, and a contact left
 * holding no place reaches, after the last of them, where `spread` says. One count enters on each, and what waited there goes on. */
typedef struct { Net *n; const u32 *r, *at; u32 w; Spread *spread; } Frame;


static void wear_part(void *ctx, u32 t, u32 from, u32 to) {   /* the contacts order[from..to), each its landings in order */
    Frame *f = ctx;
    Net *n = f->n;
    (void)t;
    for (u32 q = from; q < to; q++)
        for (u32 i = n->order[n->npend + q]; i < n->order[n->npend + q + 1]; i++) {
            const Pending *p = &n->pend[n->order[i]];
            for (u32 e = p->from; e < p->from + p->n; e++) {
                const Ring *g = &n->ring[n->pool[e].ring];
                if (g->heard == n->frames) net_wear(n, p->contact, n->pool + e, 1, n->pool[e].ring, g->brush);
            }
        }
}

/* A frame's line 5 on the card: each contact's pending landings, where the world set their rings, on its own lane. */
static void card_wears(Net *n, u32 groups) {
    card_away(n);
    u32 *a = malloc((size_t)(2 * groups + 1) * sizeof *a), ns = 0;
    Seen *seen = malloc((size_t)(n->npool + 1) * sizeof *seen);
    View *v = malloc((size_t)(groups + 1) * sizeof *v);
    if (!a || !seen || !v) { fputs("step: out of memory\n", stderr); exit(1); }
    for (u32 q = 0; q < groups; q++) {
        a[q] = n->pend[n->order[n->order[n->npend + q]]].contact, a[groups + q] = ns;
        for (u32 i = n->order[n->npend + q]; i < n->order[n->npend + q + 1]; i++) {
            const Pending *p = &n->pend[n->order[i]];
            for (u32 e = p->from; e < p->from + p->n; e++) {
                const Ring *g = &n->ring[n->pool[e].ring];
                if (g->heard == n->frames) seen[ns++] = (Seen){n->pool[e], {n->pool[e].ring, g->brush, g->len, g->world}};
            }
        }
    }
    a[2 * groups] = ns;
    Wears o = {on_card(n->dwiring), on_card(n->dreach), on_card(card_send(n, ROOM_GROUP, a, (size_t)groups * sizeof *a)),
               on_card(card_send(n, ROOM_OFROM, a + groups, (size_t)(groups + 1) * sizeof *a)),
               on_card(card_send(n, ROOM_SEEN, seen, (size_t)ns * sizeof *seen)), on_card(card_room(n, ROOM_VIEW, (size_t)groups * sizeof *v)),
               groups};
    launch(n, "step_wears", groups, &o);
    card_wait(n->card);
    card_get(n->card, v, n->droom[ROOM_VIEW], (size_t)groups * sizeof *v);
    for (u32 q = 0; q < groups; q++) heard_view(n, a[q], v[q]);
    free(a), free(seen), free(v);
}

static void reach_part(void *ctx, u32 t, u32 from, u32 to) { /* line 6: contacts left holding no place reach where spread says */
    Frame *f = ctx;
    Net *n = f->n;
    taking = &n->core[t];
    for (u32 q = from; q < to; q++) {
        u32 c = n->pend[n->order[n->order[n->npend + q]]].contact;
        if (n->wiring[c].n == 0) f->spread(n, c, f->r, f->at, f->w), staged(taking, c, NULL, NULL, 0);
    }
    taking = NULL;
}

static void take_part(void *ctx, u32 t, u32 from, u32 to) { /* the takes core t kept, made in order */
    Net *n = ctx;
    (void)t;
    for (u32 q = from; q < to; q++) {
        Core *h = &n->core[q];
        for (u32 e = 0; e < h->ntakes; e += 2 + 2 * h->takes[e + 1]) {
            u32 c = h->takes[e], m = h->takes[e + 1];
            if (m) net_take(n, c, h->takes + e + 2, h->takes + e + 2 + m, m);
            else noted(n, c);
        }
        h->ntakes = 0;
    }
}

static void frame_meet_part(void *ctx, u32 t, u32 from, u32 to) {
    Frame *f = ctx;
    Core *h = &f->n->core[t];
    h->keep = 1;
    for (u32 i = from; i < to; i++) h->key = i, meet(f->n, h, f->r[i], f->at[i], f->n->learn);
    h->keep = 0;
}

/* A wide boundary. The world sets every ring of r at once: each landing that waited is judged on its own ring, and a contact left
 * holding no place reaches, after the last of them, where `spread` says; the contacts are judged on the cores, each alone. One
 * count enters on each ring, and what waited there goes on; the rings meet on the cores, each alone, and the roads they make, the
 * contacts that reach and the piles that leave are taken in the rings' order. */
void net_frame(Net *n, const u32 *r, const u32 *at, u32 w, Spread *spread) {
    Frame f = {n, r, at, w, spread};
    u64 t = clock_ns();
    HELD_ADD(&n->frames, n->frames, 1u, "the frames heard");
    for (u32 i = 0; i < w; i++) n->ring[r[i]].brush = at[i], n->ring[r[i]].heard = n->frames;
    lose_way(n, NONE, 0);
    spent(n, NET_LOSE, &t);
    n->order = grow(n->order, &n->ordercap, 2 * n->npend + 1, sizeof *n->order);
    n->key = grow(n->key, &n->keycap, n->npend, sizeof *n->key);
    u32 groups = 0;                              /* the pending landings by contact, each contact's in the order they pended */
    for (u32 j = 0; j < n->npend; j++) n->key[j] = (u64)n->pend[j].contact << 32 | j;
    by_upper(n, n->npend);
    for (u32 j = 0; j < n->npend; j++) {
        n->order[j] = (u32)n->key[j];
        if (!j || n->key[j] >> 32 != n->key[j - 1] >> 32) n->order[n->npend + groups++] = j;
    }
    n->order[n->npend + groups] = n->npend;
    spent(n, NET_GROUP, &t);
    if (n->card && n->learn) card_wears(n, groups);
    else if (!n->card) crew_run(n->crew, groups, wear_part, &f);
    spent(n, NET_WEAR, &t);
    if (n->learn) crew_run(n->crew, groups, reach_part, &f);
    for (u32 t = 0; t < n->ncores; t++) {      /* room for what they took, a contact's all at once, in the contacts' order */
        const Core *h = &n->core[t];
        for (u32 e = 0, last = NONE; e < h->ntakes; e += 2 + 2 * h->takes[e + 1]) {
            u32 c = h->takes[e], all = 0;
            for (u32 f = e; c != last && f < h->ntakes && h->takes[f] == c; f += 2 + 2 * h->takes[f + 1]) all += h->takes[f + 1];
            if (all) room(n, c, all);
            last = c;
        }
    }
    if (n->away)                                 /* the takes become orders, in the contacts' order */
        for (u32 t = 0; t < n->ncores; t++) take_part(n, t, t, t + 1);
    else crew_run(n->crew, n->ncores, take_part, n); /* each core makes its own contacts' takes, in the room made */
    spent(n, NET_REACH, &t);
    n->npend = n->npool = 0;
    fresh(n);
    for (u32 i = 0; i < w; i++) HELD_ADD(&place(n, r[i], at[i])->lying, place(n, r[i], at[i])->lying, 1u, "a pile lying on a place");
    crew_run(n->crew, w, frame_meet_part, &f);
    spent(n, NET_FRAME_MEET, &t);
    for (u32 t = 0, b = 0, i = 0; i < w; i++) { /* in the rings' order (each core took a run of them): roads made, reaches */
        for (;;) {
            while (t < n->ncores && b >= n->core[t].nborn) t++, b = 0;
            if (t == n->ncores || n->core[t].born[b] != i) break;
            const u32 *e = n->core[t].born + b;
            u32 o = e[3];
            if (e[2] != NONE) {                  /* the road made on (ring, place) for its contact in: its own contact, now */
                const Place *x = place(n, e[1], e[2]);  /* it has the road: the meet put it there */
                Road *road = n->ring[e[1]].road + x->road;
                o = road[past(road, 0, x->roads, e[3])].out = net_contact(n, NONE, 0), n->contact[o].ring = e[1];
            }
            pend_none(n, o);
            b += 4;
        }
        u32 c = place(n, r[i], at[i])->out;
        if (n->learn && (c == NONE || n->wiring[c].n == 0)) pend_none(n, c == NONE ? net_contact(n, r[i], at[i]) : c);
    }
    for (u32 t = 0; t < n->ncores; t++) n->core[t].nborn = 0;
    for (u32 t = 0; t < n->ncores; t++) {
        Core *h = &n->core[t];
        for (u32 j = 0; j < h->nout; j++) push(n, h->out[j].contact, h->out[j].count);
        h->nout = 0;
    }
    spent(n, NET_COMMIT, &t);
    net_run(n);
}

u32 net_write_frames(Net *n, const u32 *r, u32 w, u32 most, u32 by_most, u32 *out) {
    u32 f = 0;
    for (; f < most; f++) {
        u32 *x = out + (size_t)f * w, any = 0;
        for (u32 i = 0; i < w; i++) {
            x[i] = by_most ? NONE : n->ring[r[i]].first;
            for (u32 s = 0, best = 0; by_most && s < n->nseen; s++) {
                const Place *p = &n->place[n->seen[s]];
                if (n->seen[s] - n->ring[r[i]].base < n->ring[r[i]].len && p->since > best) best = p->since, x[i] = n->seen[s] - n->ring[r[i]].base;
            }
            any |= x[i] != NONE;
        }
        if (!any) break;
        for (u32 i = 0; i < w; i++)
            if (x[i] != NONE) lose_way(n, r[i], x[i]);
        fresh(n);
        n->npend = n->npool = 0;
        for (u32 i = 0; i < w; i++)
            if (x[i] != NONE) n->ring[r[i]].brush = x[i], net_meet(n, r[i], x[i]);
        net_run(n);
    }
    n->npend = n->npool = 0;
    return f;
}

static u32 ring_of(const Net *n, u32 x) {
    u32 r = 0;
    while (x - n->ring[r].base >= n->ring[r].len) r++;
    return r;
}

u32 net_write_superposed(Net *n, u32 most, Landing *frame, u32 *size) {
    u32 f = 0;
    for (; f < most && n->nseen; f++) {
        u32 m = n->nseen;
        for (u32 s = 0; s < m; s++) {             /* in the order of the places: ring by ring, then round each ring */
            u32 x = n->seen[s], e = s;
            for (; e && n->seen[e - 1] > x; e--) n->seen[e] = n->seen[e - 1];
            n->seen[e] = x;
        }
        for (u32 s = 0; s < m; s++) {
            u32 r = ring_of(n, n->seen[s]);
            frame[s] = (Landing){r, n->seen[s] - n->ring[r].base, n->place[n->seen[s]].since};
        }
        size[f] = m;
        fresh(n);
        n->npend = n->npool = 0;
        for (u32 s = 0; s < m; s++) net_meet(n, frame[s].ring, frame[s].at);
        net_run(n);
        frame += m;
    }
    n->npend = n->npool = 0;
    return f;
}
