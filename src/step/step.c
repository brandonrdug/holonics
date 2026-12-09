/* step.c: the state and the one step (docs/THE_LAW.md). The line numbers in the comments are the law's. */
#include "step.h"

#include <stdio.h>
#include <stdlib.h>
#include <stdbit.h>
#include <stdint.h>
#include <string.h>

size_t net_regions;
Crew *net_crew;
Card *net_card;

void net_init(Net *n, size_t learn) {
    memset(n, 0, sizeof *n);
    n->learn = learn, n->regions = net_regions || net_card, n->crew = net_crew, n->ncores = crew_size(net_crew), n->card = net_card;
    n->core = nought(n->ncores, sizeof *n->core);
    for (size_t t = 0; t < n->ncores; t++) n->core[t].turn = NONE;
    n->deep = n->wide = 1;
    n->contact = records_of(CONTACT_FIELDS, CONTACT_NONE);
    n->shape = shape_of((const size_t[SHAPE_FIELDS]){1, 1, 1, 1, 1, 1, 1, 1}, REACH_FIELDS);
    n->wired = shape_of((const size_t[SHAPE_FIELDS]){1, 1, 1, 1, 1, 1, 0}, WIRING_FIELDS); /* a count of judgings where asked */
}

void net_free(Net *n) {
    for (size_t r = 0; r < n->nrings; r++)
        count_free(&n->ring[r].turns), records_free(&n->ring[r].place), records_free(&n->ring[r].wait), records_free(&n->ring[r].road);
    for (size_t t = 0; t < n->ncores; t++)
        free(n->core[t].landed), free(n->core[t].from), free(n->core[t].go), free(n->core[t].spare), free(n->core[t].out), free(n->core[t].born), free(n->core[t].made), free(n->core[t].takes), free(n->core[t].orders),
            free(n->core[t].bare), free(n->core[t].moves), free(n->core[t].inner), free(n->core[t].seen), free(n->core[t].digits),
            free(n->core[t].tring), free(n->core[t].tat);
    for (size_t t = 0; t < n->ncores; t++)
        for (size_t u = 0; n->core[t].box && u < n->ncores; u++) free(n->core[t].box[u].bound);
    for (size_t t = 0; t < n->ncores; t++) free(n->core[t].box);
    free(n->core); free(n->order); free(n->first); free(n->key); free(n->byte); free(n->bare); free(n->runmark);
    if (n->card) {
        if (n->dwiring) card_unspan(n->card, n->dwiring);
        if (n->dreach) card_unspan(n->card, n->dreach);
        for (size_t i = 0; i < ROOMS; i++) {
            if (n->droomcap[i]) card_free(n->card, n->droom[i]);
            if (n->hroomcap[i]) card_unhost(n->card, n->hroom[i]);
        }
    }
    free(n->orders);
    records_free(&n->contact);
    free(n->ring); free(n->wiring); free(n->passed); free(n->reach); free(n->queue); free(n->pend); free(n->pool); free(n->seen); free(n->seg); free(n->lpool); free(n->came);
    memset(n, 0, sizeof *n);
}

size_t net_ring(Net *n, size_t len, size_t brush, size_t world) {
    size_t r = n->nrings++;
    n->ring = room_for(n->ring, &n->ringcap, n->nrings, sizeof *n->ring);
    n->ring[r] = (Ring){len, brush, brush, world, NONE, NONE, 0, NONE, 0, NONE, 0, {0}, records_of(PLACE_FIELDS, PLACE_NONE),
                        records_of(WAIT_FIELDS, WAIT_NONE), records_of(ROAD_FIELDS, ROAD_NONE), NONE, 0};
    n->longest = len > n->longest ? len : n->longest;
    records_add(&n->ring[r].place, len);
    return r;
}

size_t net_born(Net *n, size_t r) {             /* a reach's field for a place widens at the next step that writes one */
    Ring *g = &n->ring[r];
    records_add(&g->place, 1);
    HELD_ADD(&g->len, g->len, 1, "a ring's places");
    n->longest = g->len > n->longest ? g->len : n->longest;
    return g->len - 1;
}

void net_arrivals(Count *a, const Net *n, size_t r) {
    const Ring *g = &n->ring[r];
    Count t = {0};
    Way way;
    count_of(&t, g->len), count_multiply(&t, &t, &g->turns), count_add_small(&t, g->brush);
    count_of(a, g->start), count_difference(a, &way, &t, a);
    count_free(&t);
}

static size_t words(const Net *n, size_t reaches) { /* the pool's words for that many reaches, which the card counts in a word */
    size_t w; return ckd_mul(&w, reaches, n->shape.words) || w > (word)~(word)0 ? refuse("the reach pool"), 0 : w; }

static size_t wiring_words(const Net *n, size_t contacts) { /* the wiring's words for that many contacts, counted in a word */
    size_t w; return ckd_mul(&w, contacts, n->wired.words) || w > (word)~(word)0 ? refuse("the wiring"), 0 : w; }

static Wiring wiring_of(const Net *n, size_t c) { return wire_get(&n->wired, n->wiring, c); }
static void wiring_to(Net *n, size_t c, const Wiring *k) { wire_set(&n->wired, n->wiring, c, k); }
static size_t places_of(const Net *n, size_t c) { return wire_of(&n->wired, n->wiring, c, WIRING_N); }

static void shaped(Net *n, size_t more);

/* Room in the reach pool: `need` more reaches at its end, where the first of them goes returned; a contact's field `first` is
 * widened to hold where the pool ends. */
static size_t pool_room(Net *n, size_t need) {
    size_t at = n->nreach;
    HELD_ADD(&n->nreach, n->nreach, need, "the reach pool");
    if (!n->away) n->reach = room_for(n->reach, &n->reachcap, words(n, n->nreach), sizeof *n->reach); /* on the card, room there */
    if (n->nreach > n->wired.mask[WIRING_FIRST]) shaped(n, 0);
    return at;
}

static word port(size_t v) { return in_word(v, "a value crossing to the card's word"); }
static word *reaches_of(Net *n, size_t first) { return n->reach + (size_t)first * n->shape.words; }

static void most(_Atomic size_t *m, size_t v) {       /* m becomes v where v is more: the same whichever core comes first */
    size_t was = atomic_load_explicit(m, memory_order_relaxed);
    while (v > was && !atomic_compare_exchange_weak_explicit(m, &was, v, memory_order_relaxed, memory_order_relaxed)) {}
}

static void told(Net *n, size_t c) { most(&n->deep, wire_of(&n->wired, n->wiring, c, WIRING_DEEPEST)); } /* no depth is deeper */

static View view_of(const Net *n, size_t c) {      /* the wiring as the rings read it: the processor keeps this much of it always */
    return (View){port(places_of(n, c)), port(wire_of(&n->wired, n->wiring, c, WIRING_DEEPEST))};
}

static void contacts_made(Net *n) {             /* room for every contact's record */
    records_add(&n->contact, n->ncontacts - n->contact.n);   /* each on no ring, at no turn of no segment */
    n->wiring = room_for(n->wiring, &n->wiringcap, wiring_words(n, n->ncontacts), sizeof *n->wiring);
    if (n->counting) {
        size_t had = n->passedcap;
        n->passed = room_for(n->passed, &n->passedcap, n->ncontacts, sizeof *n->passed);
        memset(n->passed + had, 0, (size_t)(n->passedcap - had) * sizeof *n->passed);
    }
}

size_t net_contact(Net *n, size_t ring, size_t at) {
    Wiring k = {pool_room(n, 1), 0, 1, 0, 0, 0, 0}; /* room for the one place line 6 may give it */
    size_t c = n->ncontacts++;
    contacts_made(n);
    field_put(&n->contact, c, CONTACT_RING, ring);
    wiring_to(n, c, &k);
    if (ring != NONE) field_put(&n->ring[ring].place, at, PLACE_OUT, c);
    return c;
}

static void keys(Net *n, size_t m, size_t contacts) { /* a key: a contact above a part's place, which takes the `low` places m needs */
    n->key = room_for(n->key, &n->keycap, m, sizeof *n->key), n->low = stdc_bit_width(m);
    if (stdc_bit_width(contacts) + n->low > stdc_bit_width(SIZE_MAX)) refuse("a sort key");
}
static size_t key_of(const Net *n, size_t contact, size_t j) { return contact << n->low | j; }
static size_t key_contact(const Net *n, size_t j) { return n->key[j] >> n->low; }
static size_t key_index(const Net *n, size_t j) { return n->key[j] & ~(SIZE_MAX << n->low); }
static bool starts(const Net *n, size_t j) { return !j || key_contact(n, j) != key_contact(n, j - 1); } /* a contact's first entry */

/* The keys put in the order of their contact, each contact's kept in the order they had, a digit at a time from the lowest (a radix
 * sort: no comparing, and nothing drawn): each core counts its run's digits, and a key moves after those with a lower digit and
 * those with its digit in the runs before. A pass costs a core its share of the keys and the crew every core's count of each digit:
 * the digit is as wide as makes the passes cost least, for these keys on these cores. */
typedef struct { Net *n; size_t shift, mask; } Pass;

static void count_part(void *ctx, size_t t, size_t from, size_t to) {
    const Pass *p = ctx;
    size_t *at = p->n->core[t].digits;
    for (size_t j = from; j < to; j++) at[p->n->key[j] >> p->shift & p->mask]++;
}

static void move_part(void *ctx, size_t t, size_t from, size_t to) {
    const Pass *p = ctx;
    size_t *at = p->n->core[t].digits;
    for (size_t j = from; j < to; j++) p->n->byte[at[p->n->key[j] >> p->shift & p->mask]++] = p->n->key[j];
}

static void by_contact(Net *n, size_t m, size_t contacts) {
    size_t width = stdc_bit_width(contacts), b = width;
    if (!m || !width) return;
    for (size_t d = 1, least = SIZE_MAX, cost; d <= width && d + stdc_bit_width(n->ncores) < stdc_bit_width(SIZE_MAX); d++)
        if ((cost = (width + d - 1) / d * (m / n->ncores + ((size_t)n->ncores << d))) < least) least = cost, b = d;
    n->byte = room_for(n->byte, &n->bytecap, m, sizeof *n->byte);
    size_t digits = (size_t)1 << b;
    for (size_t t = 0; t < n->ncores; t++) n->core[t].digits = room_for(n->core[t].digits, &n->core[t].digitcap, (size_t)digits, sizeof *n->core[t].digits);
    for (size_t shift = n->low; shift < n->low + width; shift += b) {
        Pass p = {n, shift, digits - 1};
        for (size_t t = 0; t < n->ncores; t++) memset(n->core[t].digits, 0, digits * sizeof *n->core[t].digits);
        crew_run(n->crew, m, count_part, &p);
        size_t alike = 0;
        for (size_t t = 0; t < n->ncores; t++) alike += n->core[t].digits[n->key[0] >> shift & p.mask];
        if (alike == m) continue;               /* every key has this digit alike */
        for (size_t d = 0, all = 0; d < digits; d++)
            for (size_t t = 0, k; t < n->ncores; t++) k = n->core[t].digits[d], n->core[t].digits[d] = (size_t)all, all += k;
        crew_run(n->crew, m, move_part, &p);
        size_t *k = n->key; size_t cap = n->keycap;
        n->key = n->byte, n->keycap = n->bytecap, n->byte = k, n->bytecap = cap;
    }
}

static _Thread_local Core *ordering;            /* while the cores make a frame's takes: the core whose contacts ask, which keeps
                                                  * their orders to join the rest in its contacts' order after */

static void order(Net *n, size_t c, size_t kind, size_t a, size_t b, size_t d) { /* a change asked of the wiring on the card, sent at its next phase */
    Order **o = ordering ? &ordering->orders : &n->orders;
    size_t *m = ordering ? &ordering->norders : &n->norders, *cap = ordering ? &ordering->orderscap : &n->orderscap;
    if (ordering && (!*m || (*o)[*m - 1].contact != c)) ordering->ogroups++; /* a contact's first: its orders come together */
    *o = room_for(*o, cap, *m + 1, sizeof **o);
    (*o)[(*m)++] = (Order){port(c), port(kind), port(a), port(b), port(d)};
}

/* Room for m more places: a contact whose room is too small moves its reaches to the pool's end, in a pool's room (room_past) for as
 * many as it will hold (holding none, for as many as it takes). The processor makes the room wherever the wiring is; on the card the move is an order. */
static Wiring room(Net *n, size_t c, size_t m) {
    Wiring k = wiring_of(n, c);
    size_t need;
    HELD_ADD(&need, k.n, m, "a contact's places");
    most(&n->wide, need);
    if (need <= k.cap) return k;
    size_t cap = k.n ? room_past(need) : need, to = pool_room(n, cap);
    if (n->away) order(n, c, ORDER_MOVE, to, cap, 0);
    else wire_copy(&n->shape, reaches_of(n, to), reaches_of(n, k.first), k.n);
    k.first = to, k.cap = cap;
    wiring_to(n, c, &k);
    return k;
}

static _Thread_local Core *taking;              /* while the cores judge a frame: the core whose contacts are reaching, which keeps
                                                  * what they take to be made in order after (a take makes room in the one pool) */

static void staged(Core *h, size_t c, const size_t *ring, const size_t *at, size_t m) {
    size_t all;
    HELD_ADD(&all, h->ntaken, m, "the places taken");
    h->takes = room_for(h->takes, &h->takescap, h->ntakes + 1, sizeof *h->takes);
    h->tring = room_for(h->tring, &h->tringcap, all, sizeof *h->tring), h->tat = room_for(h->tat, &h->tatcap, all, sizeof *h->tat);
    h->takes[h->ntakes++] = (Take){c, m, h->ntaken};
    if (m) memcpy(h->tring + h->ntaken, ring, (size_t)m * sizeof *ring), memcpy(h->tat + h->ntaken, at, (size_t)m * sizeof *at);
    h->ntaken = all;
}

static void reached(Net *n, size_t c, Wiring *k, size_t ring, size_t at, size_t depth) { /* one place more, in room made */
    if (n->away) {                               /* the processor keeps the places and the deepest, which the rings read */
        order(n, c, ORDER_REACH, ring, at, depth);
        k->n++, k->deepest = depth > k->deepest ? depth : k->deepest;
    } else wire_reach(k, &n->shape, reaches_of(n, k->first), ring, at, depth);
}

static void reach_one(Net *n, size_t c, size_t ring, size_t at, size_t depth) {
    Wiring k = room(n, c, 1);
    reached(n, c, &k, ring, at, depth);
    wiring_to(n, c, &k), told(n, c);
}

void net_reach(Net *n, size_t c, size_t ring, size_t at, size_t depth) {
    if (taking && depth == 1) { staged(taking, c, &ring, &at, 1); return; }
    most(&n->deep, depth), most(&n->wide, places_of(n, c) + 1);
    shaped(n, 0);
    reach_one(n, c, ring, at, depth);
}

static void take_some(Net *n, size_t c, const size_t *ring, const size_t *at, size_t m) {  /* the cores shaped the pool for these before */
    Wiring k = room(n, c, m);
    for (size_t j = 0; j < m; j++) reached(n, c, &k, ring[j], at[j], 1);
    if (n->away) order(n, c, ORDER_TOGETHER, m, 0, 0);
    else wire_together(&k, &n->shape, reaches_of(n, k.first), m);
    wiring_to(n, c, &k), told(n, c);
}

void net_take(Net *n, size_t c, const size_t *ring, const size_t *at, size_t m) {
    if (taking) { staged(taking, c, ring, at, m); return; }
    most(&n->wide, places_of(n, c) + m);
    shaped(n, 0);
    take_some(n, c, ring, at, m);
}

static void noted(Net *n, size_t c) {              /* contact c judged once more */
    if (n->away) order(n, c, ORDER_CHANGED, 0, 0, 0);
    else {
        Wiring k = wiring_of(n, c);
        k.changed++, wiring_to(n, c, &k);
    }
}

/* The port. The wiring goes to the card whole when a card phase first needs it, and comes home whole when the processor must read
 * it; between, only lists cross: contacts made, orders, piles and where brushes came, and back the landings and the views. */
static size_t card_room(Net *n, size_t i, size_t size) {   /* room i for a phase's operands, its old contents not kept */
    if (size <= n->droomcap[i]) return n->droom[i];
    if (n->droomcap[i]) card_free(n->card, n->droom[i]);
    n->droomcap[i] = room_past(size);
    return n->droom[i] = card_alloc(n->card, n->droomcap[i]);
}

static void *host_room(Net *n, size_t i, size_t size) { /* its room on the processor, its old contents not kept */
    if (size <= n->hroomcap[i]) return n->hroom[i];
    if (n->hroomcap[i]) card_wait(n->card), card_unhost(n->card, n->hroom[i]); /* nothing copies from it now */
    n->hroomcap[i] = room_past(size);
    return n->hroom[i] = card_host(n->card, n->hroomcap[i]);
}

static size_t operand(Net *n, size_t i, size_t size) {  /* room i's first `size` octets, filled on the processor, sent to the card */
    size_t at = card_room(n, i, size);
    card_send(n->card, at, n->hroom[i], size);
    return at;
}

static void card_keep(Net *n, size_t *at, size_t size) { /* room kept with its contents, grown where it lies */
    if (!*at) *at = card_span(n->card);
    card_hold(n->card, *at, size);
}

static void *on_card(size_t at) { return (void *)at; } /* an address on the card, as a kernel's operand */

static void launch(Net *n, const char *kernel, size_t lanes, void *operands) {
    void *args[] = {operands};
    card_run(n->card, kernel, lanes, args);
}

/* The orders in their contacts' order, each core a run of the sorted keys, and how many contacts its run starts; then each contact's
 * first order, placed where the runs before end. */
typedef struct { Net *n; size_t groups; } Grouping;

static void sorted_part(void *ctx, size_t t, size_t from, size_t to) {
    Net *n = ((Grouping *)ctx)->n;
    Order *sorted = n->hroom[ROOM_ORDER];
    size_t k = 0;
    for (size_t j = from; j < to; j++) sorted[j] = n->orders[key_index(n, j)], k += starts(n, j);
    n->core[t].starts = k;
}

static void grouped_part(void *ctx, size_t t, size_t from, size_t to) {
    Grouping *o = ctx;
    word *group = o->n->hroom[ROOM_OGROUP]; size_t g = o->n->core[t].starts;
    for (size_t j = from; j < to; j++)
        if (starts(o->n, j)) group[g] = port(key_contact(o->n, j)), group[o->groups + g] = port(j), g++;
}

/* What the card holds is brought up to date: contacts made since, room in the pool, and the orders, each contact's in order. Nothing
 * here waits for the card: the next launch comes after these. */
/* A grouped launch's room: a column of its contacts, then of where each one's run starts, and where the last ends. */
static size_t grouped(size_t groups) { return (groups + groups + 1) * sizeof(word); }

static void card_grown(Net *n) {                 /* room on the card for every contact and the pool, and the contacts made since */
    card_keep(n, &n->dwiring, (size_t)wiring_words(n, n->ncontacts) * sizeof *n->wiring);
    card_keep(n, &n->dreach, (size_t)words(n, n->nreach) * sizeof *n->reach);
    if (n->ncontacts > n->sent) {
        size_t size = (size_t)wiring_words(n, n->ncontacts - n->sent) * sizeof *n->wiring, at = (size_t)wiring_words(n, n->sent);
        memcpy(host_room(n, ROOM_WIRING, size), n->wiring + at, size);
        card_send(n->card, n->dwiring + at * sizeof *n->wiring, n->hroom[ROOM_WIRING], size);
        n->sent = n->ncontacts;
    }
}

static void send_orders(Net *n, size_t m, size_t groups) { /* m orders in their contacts' order, and where each contact's start */
    word *group = n->hroom[ROOM_OGROUP];
    group[groups + groups] = port(m);            /* the end of the last run */
    size_t g = operand(n, ROOM_OGROUP, grouped(groups));
    Orders d = {on_card(n->dwiring), on_card(n->dreach), n->wired, n->shape, on_card(operand(n, ROOM_ORDER, (size_t)m * sizeof(Order))), on_card(g),
                on_card(g + (size_t)groups * sizeof *group), port(groups)};
    launch(n, "step_orders", groups, &d);
}

static void card_flush(Net *n) {
    shaped(n, 0);                                /* the orders' places and depths fit before they are made */
    card_grown(n);
    if (!n->norders) return;
    size_t m = n->norders, groups = 0;
    keys(n, m, n->ncontacts);
    for (size_t j = 0; j < m; j++) n->key[j] = key_of(n, n->orders[j].contact, j);
    by_contact(n, m, n->ncontacts);
    host_room(n, ROOM_ORDER, (size_t)m * sizeof(Order));
    Grouping o = {n, 0};
    for (size_t t = 0; t < n->ncores; t++) n->core[t].starts = 0; /* a core given no part of a phase counts nothing */
    crew_run(n->crew, m, sorted_part, &o);
    for (size_t t = 0, k; t < n->ncores; t++) k = n->core[t].starts, n->core[t].starts = groups, groups += k;
    host_room(n, ROOM_OGROUP, grouped(groups));
    o.groups = groups;
    crew_run(n->crew, m, grouped_part, &o);
    send_orders(n, m, groups);
    n->norders = 0;
}

/* A frame's takes as orders: each core's are its contacts' in their order, each contact's together, so they go as they are made:
 * each core copies its own to where the cores before it end and names where each of its contacts' orders start. Orders asked
 * before them go first. */
static void takes_part(void *ctx, size_t t, size_t from, size_t to) {
    Grouping *o = ctx;
    Core *h = &o->n->core[t];
    Order *sorted = o->n->hroom[ROOM_ORDER];
    word *group = o->n->hroom[ROOM_OGROUP]; size_t g = h->gat;
    (void)from, (void)to;
    if (h->norders) memcpy(sorted + h->oat, h->orders, (size_t)h->norders * sizeof *sorted);
    for (size_t j = 0; j < h->norders; j++)
        if (!j || h->orders[j].contact != h->orders[j - 1].contact) group[g] = h->orders[j].contact, group[o->groups + g] = port(h->oat + j), g++;
    h->norders = 0;
}

static void card_takes(Net *n) {
    card_flush(n);
    size_t m = 0, groups = 0;
    for (size_t t = 0; t < n->ncores; t++) {
        Core *h = &n->core[t];
        h->oat = m, h->gat = groups;
        HELD_ADD(&m, m, h->norders, "the orders"), HELD_ADD(&groups, groups, h->ogroups, "the orders' contacts");
        h->ogroups = 0;
    }
    if (!m) return;
    host_room(n, ROOM_ORDER, (size_t)m * sizeof(Order));
    host_room(n, ROOM_OGROUP, grouped(groups));
    Grouping o = {n, groups};
    crew_run(n->crew, n->ncores, takes_part, &o);
    send_orders(n, m, groups);
}

static void card_away(Net *n) {                 /* the wiring to the card, whole if it was here */
    if (!n->away) {
        card_keep(n, &n->dwiring, (size_t)wiring_words(n, n->ncontacts) * sizeof *n->wiring);
        card_keep(n, &n->dreach, (size_t)words(n, n->nreach) * sizeof *n->reach);
        card_put(n->card, n->dwiring, n->wiring, (size_t)wiring_words(n, n->ncontacts) * sizeof *n->wiring);
        card_put(n->card, n->dreach, n->reach, (size_t)words(n, n->nreach) * sizeof *n->reach);
        free(n->reach), n->reach = NULL, n->reachcap = 0; /* the pool is on one medium */
        n->sent = n->ncontacts, n->away = 1;
    }
    card_flush(n);
}

void net_home(Net *n) {
    if (!n->away) return;
    card_flush(n);
    card_get(n->card, n->wiring, n->dwiring, (size_t)wiring_words(n, n->ncontacts) * sizeof *n->wiring);
    n->reach = room_for(n->reach, &n->reachcap, words(n, n->nreach), sizeof *n->reach);
    card_get(n->card, n->reach, n->dreach, (size_t)words(n, n->nreach) * sizeof *n->reach);
    n->away = 0;
}

static word *reaches(Net *n, size_t c) {            /* contact c's reaches, brought home if they were on the card */
    net_home(n);
    return reaches_of(n, wire_of(&n->wired, n->wiring, c, WIRING_FIRST));
}

Reach net_reached(Net *n, size_t c, size_t j) { return wire_read(&n->shape, reaches(n, c), j); }

Wiring net_wiring(Net *n, size_t c) { net_home(n); return wiring_of(n, c); }

void net_unwired(Net *n, Wiring *whole) {
    net_home(n);
    for (size_t c = 0; c < n->ncontacts; c++) whole[c] = wiring_of(n, c);
}

void net_wired(Net *n, const Wiring *whole) {    /* each field as wide as the most it holds; the steps widen it as they need */
    size_t most[SHAPE_FIELDS] = {0}, width[SHAPE_FIELDS];
    for (size_t c = 0; c < n->ncontacts; c++) {
        const Wiring *k = &whole[c];
        size_t v[WIRING_FIELDS] = {k->first, k->n, k->cap, k->i, k->held, k->deepest, k->changed};
        for (size_t f = 0; f < WIRING_FIELDS; f++) most[f] |= v[f]; /* as many binary places as the most */
    }
    for (size_t f = 0; f < WIRING_FIELDS; f++) width[f] = stdc_bit_width(most[f]) + !most[f];
    width[WIRING_CHANGED] = n->counting ? WORD_PLACES : 0;
    n->wired = shape_of(width, WIRING_FIELDS);
    n->wiring = room_for(n->wiring, &n->wiringcap, wiring_words(n, n->ncontacts), sizeof *n->wiring);
    for (size_t c = 0; c < n->ncontacts; c++) wiring_to(n, c, &whole[c]);
}

typedef struct { Net *n; Reach *whole; } Whole;

static void unpacked_part(void *ctx, size_t t, size_t from, size_t to) {
    const Whole *w = ctx;
    (void)t;
    for (size_t c = from; c < to; c++) {
        Wiring k = wiring_of(w->n, c);
        for (size_t j = 0; j < k.n; j++) w->whole[k.first + j] = wire_read(&w->n->shape, reaches_of(w->n, k.first), j);
    }
}

void net_unpacked(Net *n, Reach *whole) {        /* each contact's reaches read whole where they lie; whole is nought elsewhere */
    net_home(n);
    crew_run(n->crew, n->ncontacts, unpacked_part, &(Whole){n, whole});
}

static void packed_part(void *ctx, size_t t, size_t from, size_t to) {
    const Whole *w = ctx;
    (void)t;
    for (size_t j = from; j < to; j++) wire_write(&w->n->shape, w->n->reach, j, w->whole[j]);
}

/* The pool from reaches read whole (a store): its bounds read off the rings and the contacts, its shape what they need, a slot none. */
void net_packed(Net *n, Reach *whole, size_t m) {
    n->deep = n->wide = 1, n->longest = 0, n->nreach = 0;
    for (size_t r = 0; r < n->nrings; r++) n->longest = n->ring[r].len > n->longest ? n->ring[r].len : n->longest;
    for (size_t c = 0; c < n->ncontacts; c++) most(&n->deep, wire_of(&n->wired, n->wiring, c, WIRING_DEEPEST)), most(&n->wide, places_of(n, c));
    shaped(n, 0);
    pool_room(n, m);
    for (size_t j = 0; j < m; j++) whole[j].slot = n->shape.mask[REACH_SLOT];
    crew_run(n->crew, m, packed_part, &(Whole){n, whole});
}

/* The pools' shapes: each field wide enough for the most the next step could put there, a depth `more` deeper than any yet. A field
 * is widened, never narrowed; a pool is laid out again where it lies, on the card or the processor, a record on each lane or core:
 * in its own words if a record keeps their number, else in new room. The wiring is on both while the card holds it. */
static void relay_part(void *ctx, size_t t, size_t from, size_t to) {
    (void)t;
    for (size_t j = from; j < to; j++) wire_relay(ctx, j);
}

static word *relaid(Net *n, word *pool, size_t *cap, Relays r) {
    size_t w;
    if (ckd_mul(&w, (size_t)r.records, (size_t)r.s.words) || w > (word)~(word)0) refuse("a pool"); /* the card counts it in a word */
    if (r.s.words != r.was.words) r.to = resized(NULL, w, sizeof *pool);
    crew_run(n->crew, r.records, relay_part, &r);
    if (r.to != pool) free(pool), *cap = (size_t)w;
    return r.to;
}

static void card_relaid(Net *n, size_t *at, Relays r) { /* the records its room holds */
    size_t held = card_hold(n->card, *at, 0) / ((size_t)r.was.words * sizeof(word));
    if (held < r.records) r.records = port(held);
    size_t to = r.s.words == r.was.words ? *at : card_span(n->card);
    card_hold(n->card, to, (size_t)r.records * r.s.words * sizeof(word));
    r.from = on_card(*at), r.to = on_card(to);
    launch(n, "step_relays", r.records, &r);
    if (to != *at) card_unspan(n->card, *at), *at = to;
}

static bool widened(Shape *s, Shape *was, size_t *width, size_t fields) { /* whether a field needs more places than it has */
    bool wider = false;
    for (size_t f = 0; f < fields; f++) {
        size_t now = stdc_bit_width(s->mask[f]);
        if (width[f] > now) wider = true;
        else width[f] = now;
    }
    *was = *s;
    if (wider) *s = shape_of(width, fields);
    return wider;
}

static size_t places_for(size_t most) { return stdc_bit_width(most) + !most; } /* the binary places `most` needs */

static void shaped(Net *n, size_t more) {
    size_t deep, wide = n->wide;
    size_t width[SHAPE_FIELDS], wired[SHAPE_FIELDS];
    Shape was;
    HELD_ADD(&deep, (size_t)n->deep, more, "a depth");
    width[REACH_RING] = places_for(n->nrings ? n->nrings - 1 : 0);
    width[REACH_AT] = width[REACH_GAP] = places_for(n->longest ? n->longest - 1 : 0);
    width[REACH_DEPTH] = width[REACH_TAKEN] = places_for(deep);
    width[REACH_SLOT] = places_for(wide);        /* a slot below the most places a contact holds; none above */
    width[REACH_NOTED] = width[REACH_JOINED] = 1;
    wired[WIRING_FIRST] = places_for(n->nreach);
    wired[WIRING_N] = wired[WIRING_I] = wired[WIRING_HELD] = places_for(wide); /* a remainder is fewer than the places it came to */
    wired[WIRING_CAP] = places_for(room_past(wide)); /* a pool's room for the most a contact holds */
    wired[WIRING_DEEPEST] = places_for(deep);
    wired[WIRING_CHANGED] = n->counting ? WORD_PLACES : 0;
    if (widened(&n->shape, &was, width, REACH_FIELDS)) {
        Relays r = {n->reach, n->reach, was, n->shape, port(n->nreach), REACH_FIELDS, REACH_SLOT};
        if (!n->away) n->reach = relaid(n, n->reach, &n->reachcap, r);
        else if (n->dreach) card_relaid(n, &n->dreach, r);
    }
    if (widened(&n->wired, &was, wired, WIRING_FIELDS)) {
        Relays r = {n->wiring, n->wiring, was, n->wired, port(n->ncontacts), WIRING_FIELDS, WIRE_NONE};
        if (n->away && n->dwiring) r.records = port(n->sent), card_relaid(n, &n->dwiring, r), r.records = port(n->ncontacts);
        n->wiring = relaid(n, n->wiring, &n->wiringcap, r);
    }
}

/* Counts that came by contact c land on place `at` of ring g, and wait there, kept by c. A wait is put first on the place's list,
 * or joins the first if it came by the same contact; the list is put in its contacts' order, one wait a contact, when it is read. */
static void wait_on(Ring *g, size_t at, size_t c, size_t k) {
    Records *w = &g->wait;
    size_t first = field_of(&g->place, at, PLACE_WAIT), e = g->spare, sum;
    if (first != NONE && field_of(w, first, WAIT_FROM) == c) {
        HELD_ADD(&sum, field_of(w, first, WAIT_COUNT), k, "a waiting pile");
        field_put(w, first, WAIT_COUNT, sum);
        return;
    }
    if (e != NONE) g->spare = field_of(w, e, WAIT_NEXT);
    else e = w->n, records_add(w, 1);
    field_put(w, e, WAIT_FROM, c), field_put(w, e, WAIT_COUNT, k), field_put(w, e, WAIT_NEXT, first);
    field_put(&g->place, at, PLACE_WAIT, e);
}

/* Two lists in their contacts' order, as one, a's first where they tie: each run of one that comes before the other's head is
 * passed whole and its last joined to the other. */
static size_t merged(Records *w, size_t a, size_t b) {
    if (a == NONE || b == NONE) return a != NONE ? a : b;
    size_t fa = field_of(w, a, WAIT_FROM), fb = field_of(w, b, WAIT_FROM), head, t, x;
    bool left = fa <= fb;                        /* the list now passed is a */
    if (!left) x = a, a = b, b = x, x = fa, fa = fb, fb = x;
    for (head = a;; a = b, b = x, x = fa, fa = fb, fb = x, left = !left) {
        for (t = a; (x = field_of(w, t, WAIT_NEXT)) != NONE && ((fa = field_of(w, x, WAIT_FROM)) < fb || (left && fa == fb)); t = x);
        field_put(w, t, WAIT_NEXT, b);
        if (x == NONE) return head;
    }
}

/* The waits on place `at` in their contacts' order, those of one contact joined: a merge sort of the list's runs, kept in bins as
 * a count is kept in places, as many bins as the halvings of the waits. */
static void settle(Ring *g, size_t at) {
    Records *w = &g->wait;
    size_t bin[stdc_bit_width(w->n) + 1], top = 0, head = NONE, e = field_of(&g->place, at, PLACE_WAIT), f = NONE, from, next;
    if (e == NONE) return;
    for (from = field_of(w, e, WAIT_FROM); (f = field_of(w, e, WAIT_NEXT)) != NONE; e = f, from = next)
        if ((next = field_of(w, f, WAIT_FROM)) < from) break;
    if (f != NONE) {                             /* not already in order */
        for (e = field_of(&g->place, at, PLACE_WAIT); e != NONE;) {
            size_t run = e, i = 0;
            for (from = field_of(w, e, WAIT_FROM); (f = field_of(w, e, WAIT_NEXT)) != NONE && (next = field_of(w, f, WAIT_FROM)) >= from;)
                e = f, from = next;
            field_put(w, e, WAIT_NEXT, NONE), e = f;
            for (; i < top && bin[i] != NONE; i++) run = merged(w, bin[i], run), bin[i] = NONE;
            if (i == top) top++;
            bin[i] = run;
        }
        for (size_t i = 0; i < top; i++)
            if (bin[i] != NONE) head = merged(w, bin[i], head);
        field_put(&g->place, at, PLACE_WAIT, head);
    }
    e = field_of(&g->place, at, PLACE_WAIT);
    for (from = field_of(w, e, WAIT_FROM); (f = field_of(w, e, WAIT_NEXT)) != NONE;) {
        if ((next = field_of(w, f, WAIT_FROM)) != from) { e = f, from = next; continue; }
        size_t sum;
        HELD_ADD(&sum, field_of(w, e, WAIT_COUNT), field_of(w, f, WAIT_COUNT), "a waiting pile");
        field_put(w, e, WAIT_COUNT, sum), field_put(w, e, WAIT_NEXT, field_of(w, f, WAIT_NEXT));
        field_put(w, f, WAIT_NEXT, g->spare), g->spare = f;
    }
}

void net_settle(Net *n, size_t r, size_t at) { settle(&n->ring[r], at); }

size_t net_waiting(const Net *n, size_t r, size_t at) {
    const Ring *g = &n->ring[r];
    size_t k = field_of(&g->place, at, PLACE_STRAY);
    for (size_t w = field_of(&g->place, at, PLACE_WAIT); w != NONE; w = field_of(&g->wait, w, WAIT_NEXT))
        HELD_ADD(&k, k, field_of(&g->wait, w, WAIT_COUNT), "the counts on a place");
    return k;
}

Place net_place(const Net *n, size_t r, size_t at) {
    const Records *p = &n->ring[r].place;
    return (Place){field_of(p, at, PLACE_LYING), field_of(p, at, PLACE_STRAY), field_of(p, at, PLACE_OUT), field_of(p, at, PLACE_SINCE),
                   field_of(p, at, PLACE_WAIT), field_of(p, at, PLACE_ROAD), field_of(p, at, PLACE_ROADS)};
}

Wait net_wait(const Net *n, size_t r, size_t w) {
    const Records *p = &n->ring[r].wait;
    return (Wait){field_of(p, w, WAIT_FROM), field_of(p, w, WAIT_COUNT), field_of(p, w, WAIT_NEXT)};
}

void net_lay(Net *n, size_t r, size_t at, size_t lying) { field_put(&n->ring[r].place, at, PLACE_LYING, lying); }

static void lay_one(Ring *g, size_t at) {        /* one count enters at the place: the world's */
    size_t sum;
    HELD_ADD(&sum, field_of(&g->place, at, PLACE_LYING), 1, "a pile lying on a place");
    field_put(&g->place, at, PLACE_LYING, sum);
}

void net_clear(Net *n, size_t r, size_t at) {         /* the place's waits go back to its ring's pool */
    Ring *g = &n->ring[r];
    size_t first = field_of(&g->place, at, PLACE_WAIT), w = first;
    if (w == NONE) return;
    while (field_of(&g->wait, w, WAIT_NEXT) != NONE) w = field_of(&g->wait, w, WAIT_NEXT);
    field_put(&g->wait, w, WAIT_NEXT, g->spare), g->spare = first, field_put(&g->place, at, PLACE_WAIT, NONE);
}

size_t net_next(Net *n, size_t c) {
    word *R = reaches(n, c);
    Wiring k = wiring_of(n, c);
    return wire_next(&k, &n->shape, R);
}


/* Line 1 (wiring.h), into the core's room. */
static size_t deal(Net *n, Core *h, size_t c, size_t k) {
    Wiring t = wiring_of(n, c);
    h->landed = room_for(h->landed, &h->landedcap, t.n, sizeof *h->landed);
    h->from = room_for(h->from, &h->fromcap, t.n, sizeof *h->from);
    h->nlanded = wire_deal(&t, &n->shape, reaches_of(n, t.first), k, h->landed, h->from);
    wiring_to(n, c, &t);
    return h->nlanded;
}

static size_t card_deal_one(Net *n, Core *h, size_t c, size_t k);
static void card_judge_one(Net *n, size_t c, const Landing *l, size_t nl, size_t r, size_t at);

size_t net_deal(Net *n, size_t c, size_t k) {        /* dealt, the counts wait where they landed (those not deferred to their turn) */
    size_t nl = n->away ? card_deal_one(n, n->core, c, k) : deal(n, n->core, c, k);
    for (size_t e = 0; e < nl; e++) {
        Landing l = n->core->landed[e];
        if (!n->defer) wait_on(&n->ring[l.ring], l.at, c, l.count);
    }
    return nl;
}

/* Line 2. The brush moves one place on; a full turn goes to the ring's winding. Its time, its arrivals, is the two together. */
size_t net_come(Net *n, size_t r) {
    Ring *g = &n->ring[r];
    return g->brush = ring_on(g->brush, g->len, &g->turns);
}

/* Room in the queue for `more` piles: a ring of room for them, the piles in flight from `head` round it in the order they left. */
static void queue_room(Net *n, size_t more) {
    size_t need;
    HELD_ADD(&need, n->inflight, more, "the piles in flight");
    if (need <= n->queuecap) return;
    size_t cap = room_past(need);
    Pile *q = resized(NULL, cap, sizeof *q);
    for (size_t j = 0; j < n->inflight; j++) q[j] = n->queue[in_flight(n, j)];
    free(n->queue);
    n->queue = q, n->head = 0, n->queuecap = cap;
}

static void push(Net *n, size_t c, size_t k, bool with) { /* with: it leaves at one moment with the pile before it */
    queue_room(n, 1);
    HELD_ADD(&n->moments, n->moments, !with, "the moments");
    n->queue[in_flight(n, n->inflight++)] = (Pile){c, k, n->moments};
}

static void pend_none(Net *n, size_t c) {          /* a contact that reaches where the world next sets the brush (line 6) */
    n->pend = room_for(n->pend, &n->pendcap, n->npend + 1, sizeof *n->pend);
    n->pend[n->npend++] = (Pending){c, n->npool, 0};
}

/* A road's contact as a meet reads it. Under regions, a contact dealing in the segment is read as it stood at the meeting pile's
 * turn: after its own judging if its pile came earlier, as judged so far if it is the same pile, and before the segment if later. */
static View look(const Net *n, const Core *h, size_t o) {
    size_t turn = h->turn == NONE || field_of(&n->contact, o, CONTACT_MARK) != n->segno ? NONE : field_of(&n->contact, o, CONTACT_TURN);
    if (turn == NONE || !n->seg[turn].cn) return view_of(n, o);
    return turn < h->turn ? n->seg[turn].judged : turn == h->turn ? n->came[h->now].after : n->seg[turn].before;
}

static int ahead(Going a, Going b) { return a.deepest != b.deepest ? a.deepest > b.deepest : a.contact < b.contact; } /* a leaves first */

/* A meet's piles in the order they leave: the deepest road first, then the order the roads were made. Each is moved back past the
 * piles it should leave before, for as long as that has moved no more piles than merging them all would (each pile once a pass, a pass
 * for each halving of their number); past that, the runs they then lie in are merged pairwise, back and forth between the core's two
 * rooms, until one run holds them all. The piles' own disorder chooses which. */
static size_t run_end(const Going *g, size_t a, size_t m) { /* the end of the run in order that starts at a */
    while (++a < m && !ahead(g[a], g[a - 1]));
    return a;
}

static void leave_order(Core *h, size_t m) {
    Going *g = h->go;
    size_t moved = 0, merging = m * stdc_bit_width(m), p = 1;
    for (; p < m && moved <= merging; p++) {
        Going x = g[p];
        size_t j = p;
        while (j && ahead(x, g[j - 1])) g[j] = g[j - 1], j--;
        g[j] = x, moved += p - j;
    }
    if (p >= m) return;
    h->spare = room_for(h->spare, &h->sparecap, m, sizeof *h->spare);
    Going *from = h->go, *to = h->spare;
    for (size_t runs = 0; runs != 1;) {
        runs = 0;
        for (size_t a = 0; a < m; runs++) {
            size_t mid = run_end(from, a, m), end = mid < m ? run_end(from, mid, m) : m, i = a, j = mid, e = a;
            while (i < mid && j < end) to[e++] = ahead(from[j], from[i]) ? from[j++] : from[i++];
            while (i < mid) to[e++] = from[i++];
            while (j < end) to[e++] = from[j++];
            a = end;
        }
        to = from, from = from == h->go ? h->spare : h->go; /* the other room */
    }
    if (from != h->go) memcpy(h->go, from, m * sizeof *h->go);
}

/* The first of a place's roads, lying from `base`, from e on that came in by a contact numbered `from` or later: by halving. */
static size_t past(const Records *road, size_t base, size_t e, size_t n, size_t from) {
    while (e < n) {
        size_t mid = e + (n - e) / 2;
        if (field_of(road, base + mid, ROAD_INTO) < from) e = mid + 1;
        else n = mid;
    }
    return e;
}

static void road_put(Records *road, size_t j, Road d) { field_put(road, j, ROAD_INTO, d.into), field_put(road, j, ROAD_OUT, d.out); }

/* A ring's roads laid again in its places' order, each place's in a pool's room for them, none left between: when the rooms its
 * places left behind on moving outnumber those they hold. */
static void lay_roads(Ring *g) {
    Records *road = &g->road, q = records_of(ROAD_FIELDS, ROAD_NONE);
    q.s = road->s;
    records_add(&q, road->n - g->left);
    for (size_t at = 0, to = 0; at < g->len; at++) {
        size_t have = field_of(&g->place, at, PLACE_ROADS);
        if (!have) continue;
        memcpy(q.w + to * q.s.spans, record_at(road, field_of(&g->place, at, PLACE_ROAD)), have * q.s.spans * sizeof *q.w);
        field_put(&g->place, at, PLACE_ROAD, to), to += room_past(have);
    }
    records_free(road), *road = q, g->left = 0;
}

/* The roads a meet made join the place's, all in their contacts' order. A place's roads lie together among its ring's in a pool's
 * room for their number (room_past); when that is passed they move, together, to the end. */
static void put_roads(Ring *g, size_t at, const Road *made, size_t m) {
    if (!m) return;
    Records *road = &g->road;
    size_t have = field_of(&g->place, at, PLACE_ROADS), from = field_of(&g->place, at, PLACE_ROAD), all = have + m, to = from;
    if (all > (have ? room_past(have) : 0)) to = road->n, records_add(road, room_past(all)), g->left += have ? room_past(have) : 0;
    size_t a = have;                             /* from the back, so the roads can merge where they lie: the old roads after each
                                                  * made one move on by the made ones still to come, together */
    for (size_t b = m; b; b--) {
        size_t e = past(road, from, 0, a, made[b - 1].into);
        records_move(road, to + e + b, from + e, a - e), road_put(road, to + e + b - 1, made[b - 1]), a = e;
    }
    if (to != from) records_move(road, to, from, a);
    field_put(&g->place, at, PLACE_ROAD, to), field_put(&g->place, at, PLACE_ROADS, all);
    if (g->left > road->n - g->left) lay_roads(g);
}

/* Lines 3 and 4. Whatever lies where the brush arrives has met it, landed now or waited. The counts of each road go on by the
 * place's road for it; counts that came by no road, or by one with no way on from here, go by the place's plain road, or stay on a
 * rest. The piles leave the deepest road first, then in the order the roads were made. With `born` (the boundary while listening)
 * a road with no way on reaches where the world next sets the brush: line 6. */
static void meet(Net *n, Core *h, size_t r, size_t at, size_t born) {
    Ring *g = &n->ring[r];
    Records *x = &g->place, *w = &g->wait;
    if (!field_of(x, at, PLACE_LYING) && !field_of(x, at, PLACE_STRAY) && field_of(x, at, PLACE_WAIT) == NONE) return;
    settle(g, at);
    size_t roads = field_of(x, at, PLACE_ROADS), base = field_of(x, at, PLACE_ROAD), plain, ng = 0, e = 0; /* the waits and the
                                                  * roads both in their contacts' order: one walk */
    h->nmade = 0;
    HELD_ADD(&plain, field_of(x, at, PLACE_LYING), field_of(x, at, PLACE_STRAY), "a plain pile");
    field_put(x, at, PLACE_LYING, 0), field_put(x, at, PLACE_STRAY, 0);
    size_t first = field_of(x, at, PLACE_WAIT), last = NONE;
    for (size_t v = first, next; v != NONE; last = v, v = next) {
        const span *rec = record_at(w, v);
        size_t k = field_in(w, rec, WAIT_COUNT), from = field_in(w, rec, WAIT_FROM), o = NONE;
        next = field_in(w, rec, WAIT_NEXT);
        if (!k) continue;
        e = past(&g->road, base, e, roads, from);
        if (e < roads && field_of(&g->road, base + e, ROAD_INTO) == from) o = field_of(&g->road, base + e, ROAD_OUT);
        View s = o != NONE ? look(n, h, o) : (View){0, 0};
        if (s.places) {
            h->go = room_for(h->go, &h->gocap, ng + 1, sizeof *h->go);
            h->go[ng++] = (Going){o, k, s.deepest};
            continue;
        }
        HELD_ADD(&plain, plain, k, "a plain pile");
        if (!born) continue;
        bool made = o == NONE;                   /* a road for these counts, its contact made now or, kept, in order later */
        if (made && !h->keep) o = net_contact(n, NONE, 0), field_put(&n->contact, o, CONTACT_RING, r);
        if (made) h->made = room_for(h->made, &h->madecap, h->nmade + 1, sizeof *h->made), h->made[h->nmade++] = (Road){from, o};
        if (h->keep) {
            h->born = room_for(h->born, &h->borncap, h->nborn + 1, sizeof *h->born);
            h->born[h->nborn++] = made ? (Born){h->key, r, at, from} : (Born){h->key, r, NONE, o};
            continue;
        }
        pend_none(n, o);
    }
    put_roads(g, at, h->made, h->nmade);
    if (last != NONE) field_put(w, last, WAIT_NEXT, g->spare), g->spare = first, field_put(x, at, PLACE_WAIT, NONE); /* the waits
                                                  * go back to the ring's pool */
    h->go = room_for(h->go, &h->gocap, ng + 1, sizeof *h->go);
    size_t out = field_of(x, at, PLACE_OUT);
    View s = out != NONE ? look(n, h, out) : (View){0, 0};
    if (plain && !s.places) field_put(x, at, PLACE_LYING, plain);
    else if (plain) h->go[ng++] = (Going){out, plain, s.deepest};
    leave_order(h, ng);                          /* the deepest road first, then the order the roads were made */
    for (size_t j = 0; j < ng; j++) {            /* a road leaves this place alone, so its count is the meet's to add */
        size_t *o = n->counting ? &n->passed[h->go[j].contact] : NULL;
        if (o) HELD_ADD(o, *o, h->go[j].count, "the counts a road passed");
        if (h->keep) {                           /* a split meet: the pile joins the queue in order when every part has met */
            h->out = room_for(h->out, &h->outcap, h->nout + 1, sizeof *h->out);
            h->out[h->nout++] = (Leaving){h->go[j].contact, h->go[j].count, h->key, r, j, j && h->go[j].deepest == h->go[j - 1].deepest};
        } else push(n, h->go[j].contact, h->go[j].count, j && h->go[j].deepest == h->go[j - 1].deepest);
    }
}

void net_meet(Net *n, size_t r, size_t at) { meet(n, n->core, r, at, 0); }

/* Lines 5 and 6. */
static void judge_one(Net *n, size_t c, const Landing *l, size_t nl, size_t r, size_t at) {
    if (!n->learn) return;
    const Ring *g = &n->ring[r];
    word *R = reaches(n, c);
    Wiring k = wiring_of(n, c);
    wire_judge(&k, &n->shape, R, l, nl, r, g->len, g->world, at);
    wiring_to(n, c, &k);
    told(n, c);
}

void net_judge(Net *n, size_t c, const Landing *l, size_t nl, size_t r, size_t at) {
    shaped(n, 1);
    if (n->away && n->learn) card_judge_one(n, c, l, nl, r, at);
    else judge_one(n, c, l, nl, r, at);
}

/* At the boundary a count that landed where the world did not come has lost its road: it waits there as a plain count. With r
 * NONE, on every ring the world set in the frame just heard, where its brush stands. */
static void stray(Net *n, size_t c, Landing l) {    /* c's counts that landed at l and wait there lose their road */
    Records *x = &n->ring[l.ring].place, *pool = &n->ring[l.ring].wait;
    size_t left = l.count;
    for (size_t w = field_of(x, l.at, PLACE_WAIT); w != NONE && left; w = field_of(pool, w, WAIT_NEXT))
        if (field_of(pool, w, WAIT_FROM) == c) {
            size_t has = field_of(pool, w, WAIT_COUNT), k = left < has ? left : has, sum;
            field_put(pool, w, WAIT_COUNT, has - k), left -= k;
            HELD_ADD(&sum, field_of(x, l.at, PLACE_STRAY), k, "a stray pile");
            field_put(x, l.at, PLACE_STRAY, sum);
        }
}

static void done(Ring *g) { if (g->most_at != NONE) g->first = g->most_at; g->open = NONE; } /* a moment has landed there */
static size_t first(Ring *g) { if (g->open != NONE) done(g); return g->first; } /* read when the piles in flight have landed */
/* Her counts landed at l, from a pile that left at `moment`: whether they are the first there since the world set it. The piles of
 * one moment land together: when a moment has landed on a ring, the place holding more of her counts than any other since the world
 * set it is first; at equal counts none is, and the next moment's counts lie with them. */
static bool landed_since(Ring *g, Landing l, size_t moment) {
    size_t since = field_of(&g->place, l.at, PLACE_SINCE), sum;
    if (g->first == NONE && g->open != NONE && g->open != moment) done(g);
    HELD_ADD(&sum, since, l.count, "the counts landed on a place");
    field_put(&g->place, l.at, PLACE_SINCE, sum);
    if (sum > g->most) g->most = sum, g->most_at = l.at;
    else if (sum == g->most && l.at != g->most_at) g->most_at = NONE;
    if (g->first == NONE) g->open = moment;
    return !since;
}

static void lose_way(Net *n, size_t r, size_t at) {
    for (size_t j = 0; j < n->npend; j++)
        for (size_t e = n->pend[j].from; e < n->pend[j].from + n->pend[j].n; e++) {
            const Ring *g = &n->ring[n->pool[e].ring];
            if (r == NONE ? g->heard != n->frames || n->pool[e].at == g->brush : n->pool[e].ring != r || n->pool[e].at == at) continue;
            stray(n, n->pend[j].contact, n->pool[e]);
        }
}

/* The same when the world sets a frame, on the cores: each takes a run of the pending, and sends a landing whose ring the world set
 * elsewhere to the core that holds the ring, which takes them in the order they came. A wait loses the same counts in any order. */
static void lose_part(void *ctx, size_t t, size_t from, size_t to) {
    Net *n = ctx;
    Core *h = &n->core[t];
    if (!h->box) h->box = nought(n->ncores, sizeof *h->box);
    for (size_t j = from; j < to; j++)
        for (size_t e = n->pend[j].from; e < n->pend[j].from + n->pend[j].n; e++) {
            Landing l = n->pool[e];
            const Ring *g = &n->ring[l.ring];
            if (g->heard != n->frames || l.at == g->brush) continue;
            Box *b = &h->box[l.ring % n->ncores];
            b->bound = room_for(b->bound, &b->cap, b->n + 1, sizeof *b->bound);
            b->bound[b->n++] = (Bound){n->pend[j].contact, l, NONE};
        }
}

static void stray_part(void *ctx, size_t t, size_t from, size_t to) {
    Net *n = ctx;
    (void)from, (void)to;
    for (size_t u = 0; u < n->ncores; u++) {
        Box *b = n->core[u].box ? &n->core[u].box[t] : NULL;
        for (size_t e = 0; b && e < b->n; e++) stray(n, b->bound[e].contact, b->bound[e].l);
        if (b) b->n = 0;
    }
}

static void pend(Net *n, size_t c, const Landing *landed, size_t nl, size_t moment) {
    size_t cnt = 0;
    for (size_t e = 0; e < nl; e++) cnt += n->ring[landed[e].ring].world;
    n->pend = room_for(n->pend, &n->pendcap, n->npend + 1, sizeof *n->pend);
    n->pool = room_for(n->pool, &n->poolcap, n->npool + cnt, sizeof *n->pool);
    n->pend[n->npend++] = (Pending){c, n->npool, cnt};
    for (size_t e = 0; e < nl; e++) {
        Landing l = landed[e];
        if (!n->ring[l.ring].world) continue;
        n->pool[n->npool++] = l;
        if (landed_since(&n->ring[l.ring], l, moment)) n->seen = room_for(n->seen, &n->seencap, n->nseen + 1, sizeof *n->seen), n->seen[n->nseen++] = (Where){l.ring, l.at};
    }
}

void net_pend(Net *n, size_t c) { pend(n, c, n->core->landed, n->core->nlanded, 0); } /* the experimenter's: before any meet's moment */

static void fresh(Net *n) {     /* the world sets the boundary or lets it go: what her counts did there since is forgotten */
    for (size_t s = 0; s < n->nseen; s++) field_put(&n->ring[n->seen[s].ring].place, n->seen[s].at, PLACE_SINCE, 0);
    for (size_t r = 0; r < n->nrings && n->nseen; r++) n->ring[r].first = n->ring[r].open = n->ring[r].most_at = NONE, n->ring[r].most = 0;
    n->nseen = 0;
}

void net_world_sets(Net *n, size_t r, size_t at) {
    n->ring[r].brush = at;
    lose_way(n, r, at);
    for (size_t j = 0; j < n->npend; j++) net_judge(n, n->pend[j].contact, n->pool + n->pend[j].from, n->pend[j].n, r, at);
    n->npend = n->npool = 0;
}

static Pile pop(Net *n) {
    Pile p = n->queue[n->head];
    n->head = in_flight(n, 1);
    n->inflight--;
    return p;
}

static size_t next_ring(const Landing *l, size_t nl, size_t from) {  /* the first inner ring from `from` that a pile landed on */
    size_t r = NONE;
    for (size_t e = 0; e < nl; e++)
        if (l[e].ring >= from && l[e].ring < r) r = l[e].ring;
    return r;
}

/* The same step, its piles taken a segment at a time (reference/derive.py regions): the longest run from the front of the queue in
 * which no contact comes twice. Each contact deals alone, its counts waiting for its pile's turn on each ring; the boundary takes
 * its landings in the order the piles left; each ring moves its brush once for each pile that came, in that order; each contact is
 * judged alone; and each ring meets its piles in that order, a road's contact read as it stood at that pile's turn. The piles the
 * meets send on join the queue in the order the queue would have taken them. Each phase is split over the network's cores: by
 * contact, by ring, by contact, by ring. The piles' landings on the boundary go to the pool by contact, each core its run of piles
 * at the place the runs before it leave, and to the boundary's rings by ring; only the brushes of inner rings are taken in order by
 * core 0. */
static void tally(Net *n, Core *h, size_t j) {     /* a pile's landings counted: on the boundary, and whether any on an inner ring */
    Turn *s = &n->seg[j];
    const Landing *l = n->lpool + s->lfrom;
    size_t world = 0, inner = 0;
    for (size_t e = 0; e < s->ln; e++) world += n->ring[l[e].ring].world, inner |= !n->ring[l[e].ring].world;
    s->world = world, s->cfrom = s->cn = 0;
    h->nworld += world, h->npends += world != 0;
    if (inner) h->inner = room_for(h->inner, &h->innercap, h->ninner + 1, sizeof *h->inner), h->inner[h->ninner++] = j;
}

static size_t deal_before(const Net *n, size_t j) {  /* the piles' work before pile j: one a pile, and one for each place its contact holds */
    return j == n->nseg ? (size_t)n->nl + j : (size_t)n->seg[j].lfrom + j;
}

typedef struct { Net *n; size_t at; } Run;          /* a run of a segment's piles, from `at` */

static size_t run_before(void *ctx, size_t j) { const Run *r = ctx; return deal_before(r->n, r->at + j) - deal_before(r->n, r->at); }

static void deal_part(void *ctx, size_t t, size_t from, size_t to) {
    Net *n = ((Run *)ctx)->n;
    from += ((Run *)ctx)->at, to += ((Run *)ctx)->at;
    for (size_t j = from; j < to; j++) {
        Turn *s = &n->seg[j];
        s->ln = deal(n, &n->core[t], s->pile.contact, s->pile.count);
        if (s->ln) memcpy(n->lpool + s->lfrom, n->core[t].landed, (size_t)s->ln * sizeof *n->lpool);
        tally(n, &n->core[t], j);
    }
}

/* The boundary's landings of a run of piles (the run core t dealt): to the pool and the pending, from where the runs before end,
 * and each to the core that takes its ring, the boundary rings numbered u, u + cores, ... to core u. */
static void pend_part(void *ctx, size_t t, size_t from, size_t to) {
    Net *n = ((Run *)ctx)->n;
    from += ((Run *)ctx)->at, to += ((Run *)ctx)->at;
    Core *h = &n->core[t];
    if (!h->box) h->box = nought(n->ncores, sizeof *h->box);
    for (size_t j = from; j < to; j++) {
        const Turn *s = &n->seg[j];
        if (!s->world) continue;
        n->pend[h->pends++] = (Pending){s->pile.contact, h->pool, s->world};
        for (size_t e = s->lfrom; e < s->lfrom + s->ln; e++) {
            Landing l = n->lpool[e];
            if (!n->ring[l.ring].world) continue;
            n->pool[h->pool++] = l;
            Box *b = &h->box[l.ring % n->ncores];
            b->bound = room_for(b->bound, &b->cap, b->n + 1, sizeof *b->bound);
            b->bound[b->n++] = (Bound){s->pile.contact, l, s->pile.moment};
        }
    }
}

/* Core t takes the boundary rings numbered t, t + cores, ...: the landings each core sent it, the cores in order, so its rings' in
 * the order the piles left. Her counts wait there, and those landed on a place since are kept, a moment at a time. */
static void boundary_part(void *ctx, size_t t, size_t from, size_t to) {
    Net *n = ctx;
    Core *h = &n->core[t];
    (void)from, (void)to;
    for (size_t u = 0; u < n->ncores; u++) {
        Box *b = n->core[u].box ? &n->core[u].box[t] : NULL;
        for (size_t e = 0; b && e < b->n; e++) {
            Landing l = b->bound[e].l;
            Ring *g = &n->ring[l.ring];
            wait_on(g, l.at, b->bound[e].contact, l.count);
            if (landed_since(g, l, b->bound[e].moment)) h->seen = room_for(h->seen, &h->seencap, h->nseen + 1, sizeof *h->seen), h->seen[h->nseen++] = (Where){l.ring, l.at};
        }
        if (b) b->n = 0;
    }
}

static void judge_part(void *ctx, size_t t, size_t from, size_t to) {
    Net *n = ctx;
    (void)t;
    for (size_t j = from; j < to; j++) {
        Turn *s = &n->seg[j];
        if (!s->cn) continue;                       /* a contact judged nowhere stays as it is */
        for (size_t e = s->cfrom; e < s->cfrom + s->cn; e++) {
            judge_one(n, s->pile.contact, n->lpool + s->lfrom, s->ln, n->came[e].ring, n->came[e].at);
            Wiring k = wiring_of(n, s->pile.contact);
            n->came[e].after = wire_view(&k);
        }
        Wiring k = wiring_of(n, s->pile.contact);
        s->judged = wire_view(&k);
    }
}

static void meet_part(void *ctx, size_t t, size_t from, size_t to) {   /* the rings order[from..to), each its piles in order */
    Net *n = ctx;
    Core *h = &n->core[t];
    for (size_t q = from; q < to; q++)
        for (size_t e = n->order[q]; e != NONE; e = n->came[e].next) {
            const Turn *s = &n->seg[n->came[e].turn];
            for (size_t i = s->lfrom; i < s->lfrom + s->ln; i++)
                if (n->lpool[i].ring == n->came[e].ring)
                    wait_on(&n->ring[n->came[e].ring], n->lpool[i].at, s->pile.contact, n->lpool[i].count);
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

static size_t cycles(void) { return __builtin_readcyclecounter(); } /* the processor's own count of its time */

static void spent(Net *n, size_t phase, size_t *since) {  /* the time since `since` goes to the phase; `since` becomes now */
    size_t now = cycles();
    n->spent[phase] += now - *since, *since = now;
}

/* Line 1 on the card: each pile of the segment on a lane; its landings come back where the processor would have put them. The
 * piles' contacts, counts and rooms for landings go in one copy, filled by the cores; the landings come back in one. */
enum { PILE_CONTACT, PILE_COUNT, PILE_LFROM, PILE_COLUMNS, JUDGE_CFROM = 0, JUDGE_CN, JUDGE_COLUMNS }; /* the piles' room: a column
                                                 * of each, a word a pile; the judging's: where each pile's rings came, how many */
static size_t columns(size_t k, size_t S) { return k * S * sizeof(word); } /* where column k of piles S starts, in octets */

static void piles_part(void *ctx, size_t t, size_t from, size_t to) {
    Net *n = ctx;
    word *a = n->hroom[ROOM_PILES]; size_t S = n->nseg;
    (void)t;
    for (size_t j = from; j < to; j++) a[PILE_CONTACT * S + j] = port(n->seg[j].pile.contact), a[PILE_COUNT * S + j] = port(n->seg[j].pile.count), a[PILE_LFROM * S + j] = port(n->seg[j].lfrom);
}

static void landed_part(void *ctx, size_t t, size_t from, size_t to) { /* the card's landings to the processor's pool, and counted */
    Net *n = ((Run *)ctx)->n;
    from += ((Run *)ctx)->at, to += ((Run *)ctx)->at;
    const word *ln = n->hroom[ROOM_LN];
    const Landing *l = n->hroom[ROOM_LANDED];
    for (size_t j = from; j < to; j++) {
        Turn *s = &n->seg[j];
        s->ln = ln[j];
        if (s->ln) memcpy(n->lpool + s->lfrom, l + s->lfrom, (size_t)s->ln * sizeof *l);
        tally(n, &n->core[t], j);
    }
}

/* The segment's piles go in one copy; then each run of them is dealt on the card and its landings come back, with a mark after, so
 * the cores take a run's landings while the card deals the next. */
/* A run is as many piles as the card deals at once; one, where it deals none beside the processor. */
static size_t runs_of(const Net *n, size_t S) { size_t w = card_breadth(n->card, "step_deals"); return w && S / w > 1 ? S / w : 1; }
static size_t run_start(const Net *n, size_t S, size_t r) { size_t m = runs_of(n, S); return S / m * r + S % m * r / m; } /* r shares of S */

static void card_deals(Net *n, size_t S, size_t nl, size_t *mark) {
    card_away(n);
    host_room(n, ROOM_PILES, columns(PILE_COLUMNS, S));
    crew_run(n->crew, S, piles_part, n);
    size_t a = operand(n, ROOM_PILES, columns(PILE_COLUMNS, S)), w = sizeof(word);
    size_t landed = card_room(n, ROOM_LANDED, (size_t)nl * sizeof *n->lpool), ln = card_room(n, ROOM_LN, (size_t)S * w);
    size_t from = card_room(n, ROOM_FROM, (size_t)nl * w);
    word *lns = host_room(n, ROOM_LN, (size_t)S * w);
    Landing *ls = host_room(n, ROOM_LANDED, (size_t)nl * sizeof *ls);
    for (size_t r = 0; r < runs_of(n, S); r++) {
        size_t j = run_start(n, S, r), k = run_start(n, S, r + 1), lj = n->seg[j].lfrom, lk = k < S ? n->seg[k].lfrom : nl;
        Deals d = {on_card(n->dwiring), on_card(n->dreach), n->wired, n->shape, on_card(a + columns(PILE_CONTACT, S) + j * w), on_card(a + columns(PILE_COUNT, S) + j * w),
                   on_card(a + columns(PILE_LFROM, S) + j * w),
                   on_card(landed), on_card(from), on_card(ln + j * w), port(k - j)};
        launch(n, "step_deals", k - j, &d);
        card_fetch(n->card, lns + j, ln + j * w, (size_t)(k - j) * w);
        card_fetch(n->card, ls + lj, landed + (size_t)lj * sizeof *ls, (size_t)(lk - lj) * sizeof *ls);
        mark[r] = card_mark(n->card);
    }
}

static void heard_view(Net *n, size_t c, View v) {  /* the card's view of contact c, which the rings read and the processor's room keeps */
    most(&n->deep, v.deepest);
    wire_put(&n->wired, n->wiring, c, WIRING_N, v.places), wire_put(&n->wired, n->wiring, c, WIRING_DEEPEST, v.deepest);
}

/* Lines 5 and 6 on the card: each pile's contact judged where its rings' brushes came, in order, on its own lane; the landings and
 * the piles are those the deal left there. A segment whose piles came to no inner ring judges nothing, and sends nothing. */
static void card_judges(Net *n, size_t S) {
    if (!n->nc) return;
    word *a = host_room(n, ROOM_JUDGING, columns(JUDGE_COLUMNS, S));
    Brush *b = host_room(n, ROOM_CAME, (size_t)n->nc * sizeof *b);
    for (size_t j = 0; j < S; j++) a[JUDGE_CFROM * S + j] = port(n->seg[j].cfrom), a[JUDGE_CN * S + j] = port(n->seg[j].cn);
    for (size_t e = 0; e < n->nc; e++) {
        const Ring *g = &n->ring[n->came[e].ring];
        b[e] = (Brush){port(n->came[e].ring), port(n->came[e].at), port(g->len), port(g->world)};
    }
    size_t c = operand(n, ROOM_JUDGING, columns(JUDGE_COLUMNS, S)), v = card_room(n, ROOM_AFTER, (size_t)(n->nc + S) * sizeof(View));
    Judges j = {on_card(n->dwiring), on_card(n->dreach), n->wired, n->shape, on_card(n->droom[ROOM_PILES] + columns(PILE_CONTACT, S)),
                on_card(n->droom[ROOM_PILES] + columns(PILE_LFROM, S)), on_card(n->droom[ROOM_LN]), on_card(c + columns(JUDGE_CFROM, S)),
                on_card(c + columns(JUDGE_CN, S)), on_card(n->droom[ROOM_LANDED]),
                on_card(operand(n, ROOM_CAME, (size_t)n->nc * sizeof *b)), on_card(v), on_card(v + (size_t)n->nc * sizeof(View)), port(S), port(n->learn)};
    launch(n, "step_judges", S, &j);
    View *seen = host_room(n, ROOM_AFTER, (size_t)(n->nc + S) * sizeof *seen);
    card_fetch(n->card, seen, v, (size_t)(n->nc + S) * sizeof *seen);
    card_wait(n->card);
    for (size_t e = 0; e < n->nc; e++) n->came[e].after = seen[e];
    for (size_t i = 0; i < S; i++)
        if (n->seg[i].cn) n->seg[i].judged = seen[n->nc + i], heard_view(n, n->seg[i].pile.contact, seen[n->nc + i]);
}

/* One pile dealt, or one contact judged, outside the run while the wiring is on the card (the world setting a brush, an
 * experimenter's deal): the run's own lanes, one launch for the one contact, and home only what the processor keeps of it, its
 * landings or its view. The wiring stays where it is. */
static size_t card_deal_one(Net *n, Core *h, size_t c, size_t k) {
    size_t m = places_of(n, c), room = m ? m : 1, w = sizeof(word);
    card_away(n);                       /* the run waited on these rooms before it ended */
    h->landed = room_for(h->landed, &h->landedcap, room, sizeof *h->landed);
    h->from = room_for(h->from, &h->fromcap, room, sizeof *h->from);
    word *a = host_room(n, ROOM_PILES, columns(PILE_COLUMNS, 1));
    a[PILE_CONTACT] = port(c), a[PILE_COUNT] = port(k), a[PILE_LFROM] = 0;
    size_t p = operand(n, ROOM_PILES, columns(PILE_COLUMNS, 1)), ln = card_room(n, ROOM_LN, w);
    size_t landed = card_room(n, ROOM_LANDED, (size_t)room * sizeof *h->landed), from = card_room(n, ROOM_FROM, (size_t)room * w);
    Deals d = {on_card(n->dwiring), on_card(n->dreach), n->wired, n->shape, on_card(p + columns(PILE_CONTACT, 1)),
               on_card(p + columns(PILE_COUNT, 1)), on_card(p + columns(PILE_LFROM, 1)), on_card(landed), on_card(from), on_card(ln), 1};
    launch(n, "step_deals", 1, &d);
    word *got = host_room(n, ROOM_LN, w);
    Landing *ls = host_room(n, ROOM_LANDED, (size_t)room * sizeof *ls);
    word *fs = host_room(n, ROOM_FROM, (size_t)room * w);
    card_fetch(n->card, got, ln, w), card_fetch(n->card, ls, landed, (size_t)room * sizeof *ls), card_fetch(n->card, fs, from, (size_t)room * w);
    card_wait(n->card);
    h->nlanded = *got;
    memcpy(h->landed, ls, (size_t)h->nlanded * sizeof *ls), memcpy(h->from, fs, (size_t)h->nlanded * w);
    return h->nlanded;
}

static void card_judge_one(Net *n, size_t c, const Landing *l, size_t nl, size_t r, size_t at) {
    const Ring *g = &n->ring[r];
    size_t w = sizeof(word), room = nl ? nl : 1;
    card_away(n);
    word *a = host_room(n, ROOM_PILES, columns(PILE_COLUMNS, 1)), *j = host_room(n, ROOM_JUDGING, columns(JUDGE_COLUMNS, 1)), *ln = host_room(n, ROOM_LN, w);
    Landing *ls = host_room(n, ROOM_LANDED, (size_t)room * sizeof *ls);
    Brush *b = host_room(n, ROOM_CAME, sizeof *b);
    a[PILE_CONTACT] = port(c), a[PILE_COUNT] = 0, a[PILE_LFROM] = 0, j[JUDGE_CFROM] = 0, j[JUDGE_CN] = 1, *ln = port(nl);
    *b = (Brush){port(r), port(at), port(g->len), port(g->world)};
    if (nl) memcpy(ls, l, (size_t)nl * sizeof *ls);
    size_t p = operand(n, ROOM_PILES, columns(PILE_COLUMNS, 1)), q = operand(n, ROOM_JUDGING, columns(JUDGE_COLUMNS, 1)), k = operand(n, ROOM_LN, w);
    size_t came = 1, piles = 1;                     /* one brush came, and one pile is judged: a view after each */
    size_t v = card_room(n, ROOM_AFTER, (size_t)(came + piles) * sizeof(View));
    Judges d = {on_card(n->dwiring), on_card(n->dreach), n->wired, n->shape, on_card(p + columns(PILE_CONTACT, 1)), on_card(p + columns(PILE_LFROM, 1)),
                on_card(k), on_card(q + columns(JUDGE_CFROM, 1)), on_card(q + columns(JUDGE_CN, 1)),
                on_card(operand(n, ROOM_LANDED, (size_t)room * sizeof *ls)), on_card(operand(n, ROOM_CAME, sizeof *b)),
                on_card(v), on_card(v + (size_t)came * sizeof(View)), port(piles), port(n->learn)};
    launch(n, "step_judges", piles, &d);
    View *seen = host_room(n, ROOM_AFTER, (size_t)(came + piles) * sizeof *seen);
    card_fetch(n->card, seen, v, (size_t)(came + piles) * sizeof *seen);
    card_wait(n->card);
    heard_view(n, c, seen[came]);
}

/* A segment's piles taken from the queue, each core a run of them in order: each pile's turn, and room for a landing on each place
 * its contact reaches, counted from the start of the run; then, the runs before it counted, from the start of the segment. */
static void queue_part(void *ctx, size_t t, size_t from, size_t to) {
    Net *n = ctx;
    size_t nl = 0;
    for (size_t j = from; j < to; j++) {
        Turn *s = &n->seg[j];
        s->pile = n->queue[in_flight(n, j)];
        field_set(&n->contact, s->pile.contact, CONTACT_TURN, j); /* its room made before the cores write */
        s->lfrom = nl;
        HELD_ADD(&nl, nl, places_of(n, s->pile.contact), "a segment's landings");
    }
    n->core[t].nl = nl;
}

static void room_part(void *ctx, size_t t, size_t from, size_t to) {
    Net *n = ctx;
    for (size_t j = from; j < to; j++) n->seg[j].lfrom += n->core[t].nl;
}

/* Line 2 for a run of piles: each ring one place on for each pile that came, in the order the piles left: the piles of the run that
 * landed on an inner ring, each core's in order and the cores in order. Returns the rings come to so far this segment. */
static size_t come(Net *n, size_t nrings) {
    for (size_t t = 0; t < n->ncores; n->core[t].ninner = 0, t++)
        for (size_t i = 0; i < n->core[t].ninner; i++) {
            size_t j = n->core[t].inner[i];
            Turn *s = &n->seg[j];
            const Landing *l = n->lpool + s->lfrom;
            s->cfrom = n->nc;
            for (size_t r = next_ring(l, s->ln, 0); r != NONE; r = next_ring(l, s->ln, r + 1)) {
                if (n->ring[r].world) continue;
                n->came = room_for(n->came, &n->camecap, n->nc + 1, sizeof *n->came);
                n->came[n->nc] = (Came){r, net_come(n, r), {0, 0}, j, NONE};
                if (n->ring[r].seg != n->segno) { /* the first pile to come to the ring this segment */
                    n->ring[r].seg = n->segno, n->ring[r].last = n->nc;
                    n->order = room_for(n->order, &n->ordercap, nrings + 1, sizeof *n->order);
                    n->order[nrings++] = n->nc;
                } else n->came[n->ring[r].last].next = n->nc, n->ring[r].last = n->nc;
                n->nc++, s->cn++;
            }
            if (s->cn) s->before = view_of(n, s->pile.contact);
        }
    return nrings;
}

static void run_regions(Net *n) {
    while (n->inflight) {
        size_t S = 0, nl = 0, nrings = 0;
        size_t t = cycles();
        shaped(n, 1);                            /* a contact deals once a segment, so a depth grows by one at most */
        HELD_ADD(&n->segno, n->segno, 1u, "the segments");
        for (size_t j = 0; j < n->inflight && j < n->nseg; j++) /* as many marks asked for at once as the last segment read */
            __builtin_prefetch(record_at(&n->contact, n->queue[in_flight(n, j)].contact));
        field_room(&n->contact, CONTACT_MARK, n->segno);
        for (; S < n->inflight; S++) {           /* the longest run from the queue's front in which no contact comes twice */
            size_t c = n->queue[in_flight(n, S)].contact;
            if (field_of(&n->contact, c, CONTACT_MARK) == n->segno) break;
            field_set(&n->contact, c, CONTACT_MARK, n->segno);
        }
        if (S) field_room(&n->contact, CONTACT_TURN, S - 1); /* the cores write each pile's turn at its contact */
        n->seg = room_for(n->seg, &n->segcap, S, sizeof *n->seg);
        for (size_t t = 0; t < n->ncores; t++) n->core[t].nl = 0; /* a core given no part of a phase counts nothing */
        crew_run(n->crew, S, queue_part, n);
        for (size_t t = 0, run; t < n->ncores; t++) run = n->core[t].nl, n->core[t].nl = nl, HELD_ADD(&nl, nl, run, "a segment's landings");
        crew_run(n->crew, S, room_part, n);
        n->head = in_flight(n, S), n->inflight -= S;
        n->nseg = S, n->nl = nl;
        n->lpool = room_for(n->lpool, &n->lpoolcap, nl, sizeof *n->lpool);
        n->defer = 1;
        spent(n, NET_QUEUE, &t);
        n->nc = 0;
        size_t runs = n->card ? runs_of(n, S) : 1;
        size_t *mark = n->card ? n->runmark = room_for(n->runmark, &n->runmarkcap, runs, sizeof *n->runmark) : NULL;
        if (n->card) card_deals(n, S, nl, mark);  /* line 1 on the card, a run at a time */
        else crew_weighed(n->crew, S, run_before, deal_part, &(Run){n, 0}); /* line 1, each contact on its own */
        spent(n, NET_DEAL, &t);
        for (size_t r = 0; r < runs; r++) {          /* the cores take a run's landings while the card deals the next */
            Run run = {n, n->card ? run_start(n, S, r) : 0};
            size_t m = (n->card ? run_start(n, S, r + 1) : S) - run.at;
            if (n->card) card_reached(n->card, mark[r]), crew_weighed(n->crew, m, run_before, landed_part, &run), spent(n, NET_DEAL, &t);
            for (size_t t = 0; t < n->ncores; t++) { /* where each core's run of piles pends: after the runs before it */
                Core *h = &n->core[t];
                h->pool = n->npool, h->pends = n->npend;
                HELD_ADD(&n->npool, n->npool, h->nworld, "the boundary's landings");
                HELD_ADD(&n->npend, n->npend, h->npends, "the piles pending");
                h->nworld = h->npends = 0;
            }
            n->pool = room_for(n->pool, &n->poolcap, n->npool, sizeof *n->pool);
            n->pend = room_for(n->pend, &n->pendcap, n->npend, sizeof *n->pend);
            crew_weighed(n->crew, m, run_before, pend_part, &run); /* the boundary's landings pend in the order the piles left */
            crew_run(n->crew, n->ncores, boundary_part, n); /* her counts wait on the boundary, ring by ring */
            spent(n, NET_BOUNDARY, &t);
            nrings = come(n, nrings);             /* line 2 for the run */
            spent(n, NET_PEND, &t);
        }
        n->defer = 0;
        n->widest = S > n->widest ? S : n->widest;
        n->segments++, n->piles += S;
        for (size_t t = 0; t < n->ncores; t++) {
            Core *h = &n->core[t];
            n->seen = room_for(n->seen, &n->seencap, n->nseen + h->nseen, sizeof *n->seen);
            if (h->nseen) memcpy(n->seen + n->nseen, h->seen, (size_t)h->nseen * sizeof *n->seen);
            n->nseen += h->nseen, h->nseen = 0;
        }
        spent(n, NET_BOUNDARY, &t);
        n->rings += nrings;
        spent(n, NET_PEND, &t);
        if (n->card) card_judges(n, S);
        else crew_run(n->crew, S, judge_part, n);   /* lines 5 and 6, each contact on its own, its rings in order */
        spent(n, NET_JUDGE, &t);
        crew_run(n->crew, nrings, meet_part, n);    /* lines 3 and 4, each ring on its own, its piles in order */
        spent(n, NET_MEET, &t);
        size_t nout = 0;
        for (size_t t = 0; t < n->ncores; t++) nout += n->core[t].nout;
        if (!nout) continue;
        Leaving *all = n->core[0].out;
        if (n->ncores > 1) {
            n->core[0].out = room_for(n->core[0].out, &n->core[0].outcap, nout, sizeof *n->core[0].out);
            all = n->core[0].out;
            for (size_t t = 1, m = n->core[0].nout; t < n->ncores; m += n->core[t].nout, n->core[t].nout = 0, t++)
                if (n->core[t].nout) memcpy(all + m, n->core[t].out, (size_t)n->core[t].nout * sizeof *all);
            qsort(all, nout, sizeof *all, by_turn);
        }
        queue_room(n, nout);
        for (size_t j = 0; j < nout; j++) push(n, all[j].contact, all[j].count, all[j].with);
        n->core[0].nout = 0;
        spent(n, NET_LEAVE, &t);
    }
}

/* The step, for each pile in flight in the order it left. The rings a pile lands on are taken in the order they were made; a
 * landing on the boundary waits for the world's brush. */
void net_run(Net *n) {
    if (n->regions) { run_regions(n); return; }
    while (n->inflight) {
        Pile p = pop(n);
        size_t nl = net_deal(n, p.contact, p.count), world = 0;
        const Landing *l = n->core->landed;
        HELD_ADD(&n->piles, n->piles, 1u, "the piles dealt");
        for (size_t e = 0; e < nl; e++) world |= n->ring[l[e].ring].world;
        if (world) pend(n, p.contact, l, nl, p.moment);
        for (size_t from = 0;;) {
            size_t r = NONE;
            for (size_t e = 0; e < nl; e++)
                if (l[e].ring >= from && l[e].ring < r) r = l[e].ring;
            if (r == NONE) break;
            from = r + 1;
            if (n->ring[r].world) continue;
            size_t at = net_come(n, r);
            net_judge(n, p.contact, l, nl, r, at);
            net_meet(n, r, at);
        }
    }
}

void net_send(Net *n, size_t c, size_t k) { push(n, c, k, 0); net_run(n); net_round_trip(n); }

/* Listening. The world sets the boundary's brush on a symbol, which judges the landings that waited for it, and one new count
 * enters there. What waited on the symbol meets it and goes on with it, each road by its own. A road with no way on from the
 * symbol, and a symbol whose plain road reaches nothing, reach where the world next sets the brush: line 6. */
void net_hear(Net *n, size_t r, size_t at) {
    net_world_sets(n, r, at);
    fresh(n);
    lay_one(&n->ring[r], at);
    meet(n, n->core, r, at, n->learn);
    size_t c = field_of(&n->ring[r].place, at, PLACE_OUT);
    if (n->learn && (c == NONE || places_of(n, c) == 0)) pend_none(n, c == NONE ? net_contact(n, r, at) : c);
    net_run(n);
    net_round_trip(n);
}

/* Writing. The world lets the brush go. Her counts land a moment at a time, and the first place to hold more of them than any
 * other once a moment has landed sets it (`first`). That symbol goes on as a heard symbol does, without a new count. Nothing at
 * the boundary is judged. She stops at a symbol whose pile stays. */
size_t net_write(Net *n, size_t r, size_t *out, size_t most) {
    size_t w = 0;
    while (w < most && first(&n->ring[r]) != NONE) {
        size_t at = n->ring[r].first;
        lose_way(n, r, at);
        fresh(n);
        n->npend = n->npool = 0;
        n->ring[r].brush = at;
        out[w++] = at;
        net_meet(n, r, at);
        net_run(n);
        net_round_trip(n);
    }
    n->npend = n->npool = 0;
    return w;
}

/* A wide boundary. The world sets every ring of r at once: each landing that waited is judged on its own ring, and a contact left
 * holding no place reaches, after the last of them, where `spread` says. One count enters on each, and what waited there goes on. */
/* The pending grouped by contact, each core a run: the keys; then, sorted, each entry's place and where each contact's run starts. */
static void pend_keys_part(void *ctx, size_t t, size_t from, size_t to) {
    Net *n = ctx;
    (void)t;
    for (size_t j = from; j < to; j++) n->key[j] = key_of(n, n->pend[j].contact, j);
}

static void starts_part(void *ctx, size_t t, size_t from, size_t to) {
    Net *n = ctx;
    size_t k = 0;
    for (size_t j = from; j < to; j++) n->order[j] = key_index(n, j), k += starts(n, j);
    n->core[t].starts = k;
}

static void group_part(void *ctx, size_t t, size_t from, size_t to) {
    Net *n = ctx;
    for (size_t j = from, g = n->core[t].starts; j < to; j++)
        if (starts(n, j)) n->first[g++] = j;
}

typedef struct { Net *n; const size_t *r, *at; size_t w; Spread *spread; } Frame;


static size_t wear_before(void *ctx, size_t q) {      /* a contact's work: one, and one for each pile of it that pended */
    const Frame *f = ctx;
    return (size_t)f->n->first[q] + q;
}

static void bare(Core *h, size_t c) { h->bare = room_for(h->bare, &h->barecap, h->nbare + 1, sizeof *h->bare), h->bare[h->nbare++] = c; }

static void wear_part(void *ctx, size_t t, size_t from, size_t to) {   /* the contacts order[from..to), each its landings in order */
    Frame *f = ctx;
    Net *n = f->n;
    for (size_t q = from; q < to; q++) {
        size_t c = n->pend[n->order[n->first[q]]].contact;
        if (!n->learn) continue;
        word *R = reaches(n, c);                  /* the contact read once, worn by each landing in order, written once */
        Wiring k = wiring_of(n, c);
        for (size_t i = n->first[q]; i < n->first[q + 1]; i++) {
            const Pending *p = &n->pend[n->order[i]];
            for (size_t e = p->from; e < p->from + p->n; e++) {
                const Ring *g = &n->ring[n->pool[e].ring];
                if (g->heard == n->frames) wire_wear(&k, &n->shape, R, n->pool + e, 1, n->pool[e].ring, g->len, g->world, g->brush);
            }
        }
        wiring_to(n, c, &k), told(n, c);
        if (k.n == 0) bare(&n->core[t], c);
    }
}

/* A frame's line 5 on the card: each contact's pending landings, where the world set their rings, on its own lane. */
/* Line 5 on the card, a contact to a lane: each core lists the contacts of its run and the landings each saw where its ring's brush
 * came, from where the runs before end; the views come back, and each core tells its run's rings and keeps those left bare. */
static size_t saw(const Net *n, size_t q, Landing *seen) { /* contact q's landings on rings the world set now; written to seen if not null */
    size_t ns = 0;
    for (size_t i = n->first[q]; i < n->first[q + 1]; i++) {
        const Pending *p = &n->pend[n->order[i]];
        for (size_t e = p->from; e < p->from + p->n; e++) {
            const Ring *g = &n->ring[n->pool[e].ring];
            if (g->heard != n->frames) continue;
            if (seen) seen[ns] = n->pool[e];
            ns++;
        }
    }
    return ns;
}

static void saw_part(void *ctx, size_t t, size_t from, size_t to) {
    Frame *f = ctx;
    size_t k = 0;
    for (size_t q = from; q < to; q++) k += saw(f->n, q, NULL);
    f->n->core[t].seens = k;
}

static void seen_part(void *ctx, size_t t, size_t from, size_t to) {
    Frame *f = ctx;
    Net *n = f->n;
    word *a = n->hroom[ROOM_GROUP]; size_t groups = n->ngroups, at = n->core[t].seens;
    Landing *seen = n->hroom[ROOM_SEEN];
    for (size_t q = from; q < to; q++) a[q] = port(n->pend[n->order[n->first[q]]].contact), a[groups + q] = port(at), at += saw(n, q, seen + at);
}

static void viewed_part(void *ctx, size_t t, size_t from, size_t to) {
    Frame *f = ctx;
    Net *n = f->n;
    const word *a = n->hroom[ROOM_GROUP];
    const View *v = n->hroom[ROOM_VIEW];
    for (size_t q = from; q < to; q++) {
        heard_view(n, a[q], v[q]);
        if (!v[q].places) bare(&n->core[t], a[q]);
    }
}

static void card_wears(Net *n, Frame *f, size_t groups) {
    card_away(n);
    size_t ns = 0;
    for (size_t t = 0; t < n->ncores; t++) n->core[t].seens = 0; /* a core given no part of a phase counts nothing */
    crew_weighed(n->crew, groups, wear_before, saw_part, f);
    for (size_t t = 0, k; t < n->ncores; t++) k = n->core[t].seens, n->core[t].seens = ns, HELD_ADD(&ns, ns, k, "the landings judged");
    word *a = host_room(n, ROOM_GROUP, grouped(groups));
    host_room(n, ROOM_SEEN, (size_t)ns * sizeof(Landing));
    Brush *b = host_room(n, ROOM_BRUSH, (size_t)n->nrings * sizeof *b); /* where each ring's brush is: the world set it now or not */
    for (size_t r = 0; r < n->nrings; r++) b[r] = (Brush){port(r), port(n->ring[r].brush), port(n->ring[r].len), port(n->ring[r].world)};
    n->ngroups = groups;
    crew_weighed(n->crew, groups, wear_before, seen_part, f);
    a[groups + groups] = port(ns);               /* the end of the last run */
    size_t g = operand(n, ROOM_GROUP, grouped(groups));
    Wears o = {on_card(n->dwiring), on_card(n->dreach), n->wired, n->shape, on_card(g), on_card(g + (size_t)groups * sizeof *a),
               on_card(operand(n, ROOM_SEEN, (size_t)ns * sizeof(Landing))), on_card(operand(n, ROOM_BRUSH, (size_t)n->nrings * sizeof *b)),
               on_card(card_room(n, ROOM_VIEW, (size_t)groups * sizeof(View))), port(groups)};
    launch(n, "step_wears", groups, &o);
    card_fetch(n->card, host_room(n, ROOM_VIEW, (size_t)groups * sizeof(View)), n->droom[ROOM_VIEW], (size_t)groups * sizeof(View));
    card_wait(n->card);
    crew_run(n->crew, groups, viewed_part, f);
}

static void reach_part(void *ctx, size_t t, size_t from, size_t to) { /* line 6: contacts left holding no place reach where spread says */
    Frame *f = ctx;
    Net *n = f->n;
    taking = &n->core[t];
    for (size_t q = from; q < to; q++) f->spread(n, n->bare[q], f->r, f->at, f->w), staged(taking, n->bare[q], NULL, NULL, 0);
    taking = NULL;
    Core *h = &n->core[t];                       /* the room its contacts need for what they took, all at once */
    for (size_t e = 0, last = NONE; e < h->ntakes; e++) {
        size_t c = h->takes[e].contact, all = 0, need, cap;
        for (size_t g = e; c != last && g < h->ntakes && h->takes[g].contact == c; g++) all += h->takes[g].m;
        last = c;
        size_t places = places_of(n, c);
        HELD_ADD(&need, places, all, "a contact's places");
        most(&n->wide, need);
        if (need <= wire_of(&n->wired, n->wiring, c, WIRING_CAP)) continue;
        cap = places ? room_past(need) : need;
        h->moves = room_for(h->moves, &h->movescap, h->nmoves + 1, sizeof *h->moves);
        h->moves[h->nmoves++] = (Move){c, cap};
        HELD_ADD(&h->moved, h->moved, cap, "the reach pool");
    }
}

static void move(Net *n, Core *h, size_t e) {        /* the e-th room it made, from h->move_at on: the contact's reaches move there */
    size_t c = h->moves[e].contact, to = h->move_at, cap = h->moves[e].room;
    h->move_at += cap;
    if (n->away) order(n, c, ORDER_MOVE, to, cap, 0);
    else wire_copy(&n->shape, reaches_of(n, to), reaches_of(n, wire_of(&n->wired, n->wiring, c, WIRING_FIRST)), places_of(n, c));
    wire_put(&n->wired, n->wiring, c, WIRING_FIRST, to), wire_put(&n->wired, n->wiring, c, WIRING_CAP, cap);
}

static void take_part(void *ctx, size_t t, size_t from, size_t to) { /* the takes core t kept, made in order */
    Net *n = ctx;
    ordering = n->away ? &n->core[t] : NULL;
    for (size_t q = from; q < to; q++) {
        Core *h = &n->core[q];
        for (size_t e = 0, mv = 0; e < h->ntakes; e++) {
            Take k = h->takes[e];
            if (mv < h->nmoves && h->moves[mv].contact == k.contact) move(n, h, mv++); /* its room before its takes: its orders together */
            if (k.m) take_some(n, k.contact, h->tring + k.from, h->tat + k.from, k.m);
            else noted(n, k.contact);
        }
        h->ntakes = h->ntaken = h->nmoves = h->moved = 0;
    }
    ordering = NULL;
}

/* Each ring of a run met on core t, in order. A road made there is kept as (ring, place, contact in, ring's index), a road or a
 * symbol that reaches where the world next sets the brush as (ring, NONE, contact, index), and a symbol with no plain road yet as
 * (ring, place, NONE, index): its contact is made and reaches. The contacts the run makes and the piles that pend are counted. */
static void frame_meet_part(void *ctx, size_t t, size_t from, size_t to) {
    Frame *f = ctx;
    Net *n = f->n;
    Core *h = &n->core[t];
    h->keep = 1;
    for (size_t i = from; i < to; i++) {
        h->key = i, meet(n, h, f->r[i], f->at[i], n->learn);
        size_t c = field_of(&n->ring[f->r[i]].place, f->at[i], PLACE_OUT);
        if (!n->learn || (c != NONE && places_of(n, c))) continue;
        h->born = room_for(h->born, &h->borncap, h->nborn + 1, sizeof *h->born);
        h->born[h->nborn++] = (Born){i, f->r[i], c == NONE ? f->at[i] : NONE, c};
    }
    h->keep = 0;
    for (size_t b = 0; b < h->nborn; b++) h->makes += h->born[b].at != NONE;
}

/* What the run of rings core t met makes, at the contacts, the reach pool's room, the pending and the queue's places the runs
 * before it leave: the contacts in the order the serial step makes them, ring by ring. */
static void commit_part(void *ctx, size_t t, size_t from, size_t to) {
    Net *n = ctx;
    Core *h = &n->core[t];
    (void)from, (void)to;
    for (size_t b = 0; b < h->nborn; b++) {
        Born e = h->born[b];
        size_t o = e.contact;
        if (e.at != NONE) {                      /* a contact made now: a road's (its contact in) or a symbol's plain road */
            o = h->made_at++;
            field_set(&n->contact, o, CONTACT_RING, e.ring);   /* at no turn of no segment, as made */
            wiring_to(n, o, &(Wiring){h->reach_at++, 0, 1, 0, 0, 0, 0}); /* room for the one place line 6 may give it */
            Ring *g = &n->ring[e.ring];
            size_t base = field_of(&g->place, e.at, PLACE_ROAD);
            if (e.contact == NONE) field_put(&g->place, e.at, PLACE_OUT, o);
            else field_put(&g->road, base + past(&g->road, base, 0, field_of(&g->place, e.at, PLACE_ROADS), e.contact), ROAD_OUT, o); /* the
                                                  * meet put the road there: its own contact, now */
        }
        n->pend[h->pends++] = (Pending){o, n->npool, 0};
    }
    for (size_t j = 0; j < h->nout; j++)
        h->moment_at += !h->out[j].with, n->queue[in_flight(n, h->queue_at++)] = (Pile){h->out[j].contact, h->out[j].count, h->moment_at};
    h->nborn = h->nout = 0;
}

/* A wide boundary. The world sets every ring of r at once: each landing that waited is judged on its own ring, and a contact left
 * holding no place reaches, after the last of them, where `spread` says; the contacts are judged on the cores, each alone. One
 * count enters on each ring, and what waited there goes on; the rings meet on the cores, each alone, and the roads they make, the
 * contacts that reach and the piles that leave are taken in the rings' order. */
void net_frame(Net *n, const size_t *r, const size_t *at, size_t w, Spread *spread) {
    Frame f = {n, r, at, w, spread};
    size_t t = cycles();
    HELD_ADD(&n->frames, n->frames, 1u, "the frames heard");
    for (size_t i = 0; i < w; i++) n->ring[r[i]].brush = at[i], n->ring[r[i]].heard = n->frames;
    crew_run(n->crew, n->npend, lose_part, n);
    crew_run(n->crew, n->ncores, stray_part, n);
    spent(n, NET_LOSE, &t);
    n->order = room_for(n->order, &n->ordercap, n->npend, sizeof *n->order);
    keys(n, n->npend, n->ncontacts);
    size_t groups = 0;                              /* the pending landings by contact, each contact's in the order they pended */
    crew_run(n->crew, n->npend, pend_keys_part, n);
    by_contact(n, n->npend, n->ncontacts);
    for (size_t t = 0; t < n->ncores; t++) n->core[t].starts = 0;
    crew_run(n->crew, n->npend, starts_part, n);
    for (size_t t = 0, k; t < n->ncores; t++) k = n->core[t].starts, n->core[t].starts = groups, groups += k;
    n->first = room_for(n->first, &n->firstcap, groups + 1, sizeof *n->first);
    crew_run(n->crew, n->npend, group_part, n);
    n->first[groups] = n->npend;                 /* the end of the last contact's run */
    spent(n, NET_GROUP, &t);
    size_t since = (n->regions ? n->segments : n->piles) - n->framed; /* a contact deals once a segment (a pile, one at a time),
                                                  * so none of its places was landed on, and is worn deeper, more often since */
    shaped(n, since);
    if (n->card && n->learn) card_wears(n, &f, groups);
    else if (!n->card) crew_weighed(n->crew, groups, wear_before, wear_part, &f);
    n->framed = n->regions ? n->segments : n->piles;
    spent(n, NET_WEAR, &t);
    size_t nbare = 0;                               /* the contacts left holding no place, in their order */
    for (size_t t = 0; t < n->ncores; t++) nbare += n->core[t].nbare;
    n->bare = room_for(n->bare, &n->barecap, nbare, sizeof *n->bare);
    for (size_t t = 0, m = 0; t < n->ncores; m += n->core[t].nbare, n->core[t].nbare = 0, t++)
        if (n->core[t].nbare) memcpy(n->bare + m, n->core[t].bare, (size_t)n->core[t].nbare * sizeof *n->bare);
    crew_run(n->crew, nbare, reach_part, &f);
    shaped(n, 0);                                /* room in each field for what they take */
    size_t moved = 0;                               /* room for what they took at the pool's end, in the contacts' order */
    for (size_t t = 0; t < n->ncores; t++) n->core[t].move_at = moved, HELD_ADD(&moved, moved, n->core[t].moved, "the reach pool");
    for (size_t t = 0, at = pool_room(n, moved); t < n->ncores; t++) n->core[t].move_at += at;
    crew_run(n->crew, n->ncores, take_part, n);  /* each core makes its own contacts' takes, in the room made */
    if (n->away) card_takes(n);                  /* on the card they are orders, which it makes while the rings meet */
    spent(n, NET_REACH, &t);
    n->npend = n->npool = 0;
    fresh(n);
    for (size_t i = 0; i < w; i++) lay_one(&n->ring[r[i]], at[i]);
    for (size_t t = 0; t < n->ncores; t++) n->core[t].makes = 0;
    crew_run(n->crew, w, frame_meet_part, &f);
    spent(n, NET_FRAME_MEET, &t);
    size_t makes = 0, pends = 0, piles = 0;        /* in the rings' order (each core took a run of them): roads made, reaches */
    for (size_t t = 0; t < n->ncores; t++) {
        Core *h = &n->core[t];
        h->made_at = n->ncontacts + makes, h->pends = n->npend + pends, h->queue_at = n->inflight + piles, h->moment_at = n->moments;
        for (size_t j = 0; j < h->nout; j++) HELD_ADD(&n->moments, n->moments, !h->out[j].with, "the moments");
        HELD_ADD(&makes, makes, h->makes, "the contacts made");
        HELD_ADD(&pends, pends, h->nborn, "the piles pending");
        HELD_ADD(&piles, piles, h->nout, "the piles in flight");
    }
    size_t made = pool_room(n, makes);              /* before the contacts are, so a wider wiring is laid out for those that are */
    HELD_ADD(&n->ncontacts, n->ncontacts, makes, "the contacts");
    HELD_ADD(&n->npend, n->npend, pends, "the piles pending");
    contacts_made(n);
    field_room(&n->contact, CONTACT_RING, n->nrings - 1); /* the cores set the rings of the contacts they make */
    n->pend = room_for(n->pend, &n->pendcap, n->npend, sizeof *n->pend);
    queue_room(n, piles);
    for (size_t t = 0, at = made; t < n->ncores; at += n->core[t].makes, t++) n->core[t].reach_at = at;
    crew_run(n->crew, n->ncores, commit_part, n);
    n->inflight += piles;
    spent(n, NET_COMMIT, &t);
    net_run(n);
    net_round_trip(n);
}

size_t net_write_frames(Net *n, const size_t *r, size_t w, size_t most, size_t by_most, size_t *out) {
    size_t f = 0;
    for (; f < most; f++) {
        size_t *x = out + (size_t)f * w, any = 0;
        for (size_t i = 0; i < w; i++) {
            x[i] = by_most ? NONE : first(&n->ring[r[i]]);
            const Ring *g = &n->ring[r[i]];
            for (size_t s = 0, best = 0, since; by_most && s < n->nseen; s++)
                if (n->seen[s].ring == r[i] && (since = field_of(&g->place, n->seen[s].at, PLACE_SINCE)) > best)
                    best = since, x[i] = n->seen[s].at;
            any |= x[i] != NONE;
        }
        if (!any) break;
        for (size_t i = 0; i < w; i++)
            if (x[i] != NONE) lose_way(n, r[i], x[i]);
        fresh(n);
        n->npend = n->npool = 0;
        for (size_t i = 0; i < w; i++)
            if (x[i] != NONE) n->ring[r[i]].brush = x[i], net_meet(n, r[i], x[i]);
        net_run(n);
        net_round_trip(n);
    }
    n->npend = n->npool = 0;
    return f;
}

size_t net_write_superposed(Net *n, size_t most, Landing *frame, size_t *size) {
    size_t f = 0;
    for (; f < most && n->nseen; f++) {
        size_t m = n->nseen;
        for (size_t s = 0; s < m; s++) {             /* in the order of the places: ring by ring, then round each ring */
            Where x = n->seen[s];
            size_t e = s;
            for (; e && (n->seen[e - 1].ring > x.ring || (n->seen[e - 1].ring == x.ring && n->seen[e - 1].at > x.at)); e--) n->seen[e] = n->seen[e - 1];
            n->seen[e] = x;
        }
        for (size_t s = 0; s < m; s++) {
            Where x = n->seen[s];
            frame[s] = (Landing){port(x.ring), port(x.at), port(field_of(&n->ring[x.ring].place, x.at, PLACE_SINCE))};
        }
        size[f] = m;
        fresh(n);
        n->npend = n->npool = 0;
        for (size_t s = 0; s < m; s++) net_meet(n, frame[s].ring, frame[s].at);
        net_run(n);
        net_round_trip(n);
        frame += m;
    }
    n->npend = n->npool = 0;
    return f;
}
