/* step.c: the state and the one step (docs/THE_LAW.md). The line numbers in the comments are the law's. */
#include "step.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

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

void net_init(Net *n, u32 learn) { memset(n, 0, sizeof *n); n->learn = learn; n->regions = net_regions; n->turn = NONE; }

void net_free(Net *n) {
    for (u32 c = 0; c < n->ncontacts; c++) free(n->contact[c].reach);
    for (u32 r = 0; r < n->nrings; r++) count_free(&n->ring[r].turns), free(n->ring[r].wait), free(n->ring[r].road);
    free(n->ring); free(n->place); free(n->contact); free(n->queue); free(n->go); free(n->landed);
    free(n->from); free(n->pend); free(n->pool); free(n->seen); free(n->seg); free(n->lpool); free(n->came);
    memset(n, 0, sizeof *n);
}

u32 net_ring(Net *n, u32 len, u32 brush, u32 world) {
    u32 r = n->nrings++;
    n->ring = grow(n->ring, &n->ringcap, n->nrings, sizeof *n->ring);
    n->ring[r] = (Ring){n->nplaces, len, brush, brush, world, NONE, 0, 0, {0}, NULL, 0, 0, NONE, NULL, 0, 0};
    n->place = grow(n->place, &n->placecap, n->nplaces + len, sizeof *n->place);
    for (u32 j = 0; j < len; j++) n->place[n->nplaces + j] = (Place){0, 0, NONE, 0, NONE, NONE};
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

u32 net_contact(Net *n, u32 ring, u32 at) {
    u32 c = n->ncontacts++;
    n->contact = grow(n->contact, &n->contactcap, n->ncontacts, sizeof *n->contact);
    memset(&n->contact[c], 0, sizeof n->contact[c]);
    n->contact[c].ring = ring;
    if (ring != NONE) n->place[n->ring[ring].base + at].out = c;
    return c;
}

void net_reach(Net *n, u32 c, u32 ring, u32 at, u32 depth) {
    Contact *k = &n->contact[c];
    k->reach = grow(k->reach, &k->cap, k->n + 1, sizeof *k->reach);
    HELD_ADD(&k->moments, k->moments, 1u, "a contact's moments");
    k->reach[k->n++] = (Reach){ring, at, depth, 0, 0, 0, NONE, k->moments};
    k->deepest = depth > k->deepest ? depth : k->deepest;
}

void net_take(Net *n, u32 c, const u32 *ring, const u32 *at, u32 m) {
    for (u32 j = 0; j < m; j++) net_reach(n, c, ring[j], at[j], 1);
    for (u32 j = 0; j < m; j++) n->contact[c].reach[n->contact[c].n - 1 - j].moment = n->contact[c].moments;
}

static Place *place(Net *n, u32 r, u32 at) { return &n->place[n->ring[r].base + at]; }

/* Counts that came by contact c land on x, a place of ring g, and wait there, kept by c, the contacts in their order. */
static void wait_on(Ring *g, Place *x, u32 c, u32 k) {
    u32 prev = NONE, w = x->wait;
    for (; w != NONE && g->wait[w].from < c; w = g->wait[w].next) prev = w;
    if (w != NONE && g->wait[w].from == c) { HELD_ADD(&g->wait[w].count, g->wait[w].count, k, "a waiting pile"); return; }
    u32 e = g->spare;
    if (e != NONE) g->spare = g->wait[e].next;
    else g->wait = grow(g->wait, &g->waitcap, g->nwait + 1, sizeof *g->wait), e = g->nwait++;
    g->wait[e] = (Wait){c, k, w};
    if (prev == NONE) x->wait = e;
    else g->wait[prev].next = e;
}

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

/* A place let go is forgotten with its distance; the contact keeps its position in the round. */
static void let_go(Contact *k, u32 j) {
    memmove(&k->reach[j], &k->reach[j + 1], (size_t)(k->n - j - 1) * sizeof *k->reach);
    k->n--;
    if (j < k->i) k->i--;
    if (k->i >= k->n) k->i = 0;
}

/* The first place from the contact's position that has not taken its depth this round. When every place has, a new round begins
 * at that position. A scan passes over the places that are full, so a round costs the passes times the places. */
u32 net_next(Net *n, u32 c) {
    Contact *t = &n->contact[c];
    for (u32 m = 0, j = t->i; m < t->n; m++, j = j + 1 == t->n ? 0 : j + 1)
        if (t->reach[j].taken < t->reach[j].depth) return j;
    for (u32 j = 0; j < t->n; j++) t->reach[j].taken = 0;
    return t->i;
}

static void land(Net *n, u32 c, u32 j) {          /* one count of contact c lands on its reach j */
    Reach *p = &n->contact[c].reach[j];
    if (p->slot == NONE) { p->slot = n->nlanded; n->from[n->nlanded] = j; n->landed[n->nlanded++] = (Landing){p->ring, p->at, 0}; }
    n->landed[p->slot].count++;
    p->taken++;
    if (!n->defer || n->ring[p->ring].world) wait_on(&n->ring[p->ring], place(n, p->ring, p->at), c, 1);
}

/* Line 1. The pile is dealt one count at a time, in passes over the places reached, in order: a pass gives one count to each place
 * that has not yet taken as many in the round as its depth. Places taken at one moment have no order: they take their counts of a
 * pass together, and a remainder too few for them waits at the contact for its next pile. The counts wait where they land. */
u32 net_deal(Net *n, u32 c, u32 k) {
    Contact *t = &n->contact[c];
    n->nlanded = 0;
    if (t->n == 0) return 0;                     /* a contact holding no place deals nothing: the pile is where it was */
    HELD_ADD(&k, k, t->held, "a pile");
    t->held = 0;
    n->landed = grow(n->landed, &n->landedcap, t->n, sizeof *n->landed);
    n->from = grow(n->from, &n->fromcap, t->n, sizeof *n->from);
    if (t->n == 1 && k && t->reach[0].depth) { /* one place takes every count of every pass: the pile lands whole */
        Reach *p = &t->reach[0];
        u64 t = (u64)p->taken + k;               /* the round wraps here: a place takes its depth a round */
        p->taken = t > p->depth ? (u32)((t - p->depth - 1) % p->depth + 1) : (u32)t;
        if (!n->defer || n->ring[p->ring].world) wait_on(&n->ring[p->ring], place(n, p->ring, p->at), c, k);
        n->landed[0] = (Landing){p->ring, p->at, k};
        return n->nlanded = 1;
    }
    while (k) {
        u32 j = net_next(n, c), a = j, b = j, m = 0;
        while (a && t->reach[a - 1].moment == t->reach[j].moment) a--;
        while (b < t->n && t->reach[b].moment == t->reach[j].moment) b++;
        for (u32 e = a; e < b; e++) m += t->reach[e].taken < t->reach[e].depth;
        if (k < m || !m) break;
        for (u32 e = a; e < b; e++)
            if (t->reach[e].taken < t->reach[e].depth) land(n, c, e);
        k -= m;
        t->i = b == t->n ? 0 : b;
    }
    t->held = k;
    for (u32 e = 0; e < n->nlanded; e++) t->reach[n->from[e]].slot = NONE;
    return n->nlanded;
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

static View view(const Contact *k) { return (View){k->n > 0, k->deepest}; }

static void deepen(Contact *k, Reach *p) {      /* a depth one more */
    HELD_ADD(&p->depth, p->depth, 1u, "a depth");
    k->deepest = p->depth > k->deepest ? p->depth : k->deepest;
}

static u32 shallow(Contact *k, Reach *p) {      /* a depth one less; returns it */
    if (p->depth-- == k->deepest) {
        k->deepest = 0;
        for (u32 j = 0; j < k->n; j++) k->deepest = k->reach[j].depth > k->deepest ? k->reach[j].depth : k->deepest;
    }
    return p->depth;
}

/* A road's contact as a meet reads it. Under regions, a contact dealing in the segment is read as it stood at the meeting pile's
 * turn: after its own judging if its pile came earlier, as judged so far if it is the same pile, and before the segment if later. */
static View look(const Net *n, u32 o) {
    const Contact *k = &n->contact[o];
    if (n->turn == NONE || k->seg != n->segno || !n->seg[k->turn].cn) return view(k);
    return k->turn < n->turn ? n->seg[k->turn].judged : k->turn == n->turn ? n->came[n->now].after : n->seg[k->turn].before;
}

static int by_depth(const void *p, const void *q) {
    const Going *a = p, *b = q;
    return a->deepest != b->deepest ? (a->deepest < b->deepest) - (a->deepest > b->deepest) : (a->contact > b->contact) - (a->contact < b->contact);
}

/* Lines 3 and 4. Whatever lies where the brush arrives has met it, landed now or waited. The counts of each road go on by the
 * place's road for it; counts that came by no road, or by one with no way on from here, go by the place's plain road, or stay on a
 * rest. The piles leave the deepest road first, then in the order the roads were made. With `born` (the boundary while listening)
 * a road with no way on reaches where the world next sets the brush: line 6. */
static void meet(Net *n, u32 r, u32 at, u32 born) {
    Place *x = place(n, r, at);
    Ring *g = &n->ring[r];
    if (!x->lying && !x->stray && x->wait == NONE) return;
    u32 plain, ng = 0, e = x->road, before = NONE;  /* the waits and the roads are both in their contacts' order: one walk */
    HELD_ADD(&plain, x->lying, x->stray, "a plain pile");
    x->lying = x->stray = 0;
    for (u32 w = x->wait; w != NONE; w = g->wait[w].next) {
        u32 k = g->wait[w].count, from = g->wait[w].from, o = NONE;
        if (!k) continue;
        while (e != NONE && g->road[e].into < from) before = e, e = g->road[e].next;
        if (e != NONE && g->road[e].into == from) o = g->road[e].out;
        View v = o != NONE ? look(n, o) : (View){0, 0};
        if (v.has) {
            n->go = grow(n->go, &n->gocap, ng + 2, sizeof *n->go);
            n->go[ng++] = (Going){o, k, v.deepest};
            continue;
        }
        HELD_ADD(&plain, plain, k, "a plain pile");
        if (!born) continue;
        if (o == NONE) {
            o = net_contact(n, NONE, 0);
            n->contact[o].ring = r;
            g->road = grow(g->road, &g->roadcap, g->nroad + 1, sizeof *g->road);
            g->road[g->nroad] = (Road){from, o, e};
            if (before == NONE) x->road = g->nroad;
            else g->road[before].next = g->nroad;
            before = g->nroad++;
        }
        pend_none(n, o);
    }
    net_clear(n, r, at);
    n->go = grow(n->go, &n->gocap, ng + 1, sizeof *n->go);
    View v = x->out != NONE ? look(n, x->out) : (View){0, 0};
    if (plain && !v.has) x->lying = plain;
    else if (plain) n->go[ng++] = (Going){x->out, plain, v.deepest};
    qsort(n->go, ng, sizeof *n->go, by_depth);   /* the deepest road first, then the order the roads were made */
    for (u32 j = 0; j < ng; j++) {
        Contact *o = &n->contact[n->go[j].contact];
        HELD_ADD(&o->passed, o->passed, n->go[j].count, "the counts a road passed");
        push(n, n->go[j].contact, n->go[j].count);
    }
}

void net_meet(Net *n, u32 r, u32 at) { meet(n, r, at, 0); }

static u32 find(const Contact *k, u32 ring, u32 at) {
    for (u32 j = 0; j < k->n; j++)
        if (k->reach[j].ring == ring && k->reach[j].at == at) return j;
    return NONE;
}

/* Line 5, for the one contact c whose counts landed at l when the brush of ring r came to `at`. */
void net_wear(Net *n, u32 c, const Landing *l, u32 nl, u32 r, u32 at) {
    if (!n->learn) return;
    Contact *k = &n->contact[c];
    const Ring *g = &n->ring[r];
    for (u32 e = 0; e < nl; e++) {
        u32 j = l[e].ring == r ? find(k, r, l[e].at) : NONE;
        if (j == NONE) continue;
        Reach *p = &k->reach[j];
        k->changed++;
        if (g->world) {          /* the world's brush jumps: in step only where it came to the counts */
            if (l[e].at == at) deepen(k, p);
            else if (shallow(k, p) == 0) let_go(k, j);
            continue;
        }
        u32 gap = ring_ahead(g->len, at, l[e].at);   /* counted forward from where the brush arrived */
        if (p->noted && p->gap == gap) deepen(k, p);
        else if (p->noted && shallow(k, p) == 0) { let_go(k, j); continue; }
        p->gap = gap;
        p->noted = 1;
    }
}

/* Lines 5 and 6. */
void net_judge(Net *n, u32 c, const Landing *l, u32 nl, u32 r, u32 at) {
    net_wear(n, c, l, nl, r, at);
    Contact *k = &n->contact[c];
    const Ring *g = &n->ring[r];
    if (n->learn && k->n == 0) { /* line 6: a contact left holding no place reaches where the brush came */
        net_reach(n, c, r, at, 1);
        if (!g->world) { k->reach[0].gap = 0; k->reach[0].noted = 1; }
        k->changed++;
    }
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
            for (u32 w = x->wait; w != NONE; w = pool[w].next)
                if (pool[w].from == n->pend[j].contact) {
                    u32 k = n->pool[e].count < pool[w].count ? n->pool[e].count : pool[w].count;
                    pool[w].count -= k;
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

void net_pend(Net *n, u32 c) { pend(n, c, n->landed, n->nlanded); }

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
 * which no contact comes twice. Each contact deals alone, its counts on inner rings waiting for its pile's turn there; the boundary
 * takes its landings in the order the piles left; each ring moves its brush once for each pile that came, in that order; each
 * contact is judged alone; and each ring meets its piles in that order, a road's contact read as it stood at that pile's turn.
 * Every phase is a set of independent parts, and here they run one after another. */
static void run_regions(Net *n) {
    while (n->inflight) {
        u32 S = 0, nl;
        HELD_ADD(&n->segno, n->segno, 1u, "the segments");
        while (n->inflight && n->contact[n->queue[n->head].contact].seg != n->segno) {
            n->seg = grow(n->seg, &n->segcap, S + 1, sizeof *n->seg);
            n->seg[S].pile = pop(n);
            n->contact[n->seg[S].pile.contact].seg = n->segno, n->contact[n->seg[S].pile.contact].turn = S;
            S++;
        }
        n->nl = n->nc = 0;
        n->defer = 1;
        for (u32 j = 0; j < S; j++) {               /* line 1, each contact on its own */
            Turn *t = &n->seg[j];
            nl = net_deal(n, t->pile.contact, t->pile.count);
            n->lpool = grow(n->lpool, &n->lpoolcap, n->nl + nl, sizeof *n->lpool);
            memcpy(n->lpool + n->nl, n->landed, (size_t)nl * sizeof *n->landed);
            t->lfrom = n->nl, t->ln = nl, n->nl += nl;
        }
        n->defer = 0;
        n->widest = S > n->widest ? S : n->widest;
        n->segments++, n->piles += S;
        for (u32 j = 0; j < S; j++) {               /* the boundary, in the order the piles left */
            const Turn *t = &n->seg[j];
            u32 world = 0;
            for (u32 e = 0; e < t->ln; e++) world |= n->ring[n->lpool[t->lfrom + e].ring].world;
            if (world) pend(n, t->pile.contact, n->lpool + t->lfrom, t->ln);
        }
        for (u32 j = 0; j < S; j++) {               /* line 2, each ring on its own: one place on for each pile that came */
            Turn *t = &n->seg[j];
            const Landing *l = n->lpool + t->lfrom;
            t->cfrom = n->nc, t->cn = 0;
            for (u32 r = next_ring(l, t->ln, 0); r != NONE; r = next_ring(l, t->ln, r + 1)) {
                if (n->ring[r].world) continue;
                n->came = grow(n->came, &n->camecap, n->nc + 1, sizeof *n->came);
                n->came[n->nc++] = (Came){r, net_come(n, r), {0, 0}};
                t->cn++;
                n->rings += n->ring[r].seg != n->segno, n->ring[r].seg = n->segno;
            }
            if (t->cn) t->before = view(&n->contact[t->pile.contact]);   /* a contact judged nowhere stays as it is */
        }
        for (u32 j = 0; j < S; j++) {               /* lines 5 and 6, each contact on its own, its rings in order */
            Turn *t = &n->seg[j];
            for (u32 e = t->cfrom; e < t->cfrom + t->cn; e++) {
                net_judge(n, t->pile.contact, n->lpool + t->lfrom, t->ln, n->came[e].ring, n->came[e].at);
                n->came[e].after = view(&n->contact[t->pile.contact]);
            }
            if (t->cn) t->judged = view(&n->contact[t->pile.contact]);
        }
        for (u32 j = 0; j < S; j++)                 /* lines 3 and 4, each ring on its own, its piles in the order they left */
            for (u32 e = n->seg[j].cfrom; e < n->seg[j].cfrom + n->seg[j].cn; e++) {
                const Landing *l = n->lpool + n->seg[j].lfrom;
                for (u32 q = 0; q < n->seg[j].ln; q++)
                    if (l[q].ring == n->came[e].ring)
                        wait_on(&n->ring[l[q].ring], place(n, l[q].ring, l[q].at), n->seg[j].pile.contact, l[q].count);
                n->turn = j, n->now = e;
                meet(n, n->came[e].ring, n->came[e].at, 0);
            }
        n->turn = NONE;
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
        HELD_ADD(&n->piles, n->piles, 1u, "the piles dealt");
        for (u32 e = 0; e < nl; e++) world |= n->ring[n->landed[e].ring].world;
        if (world) net_pend(n, p.contact);
        for (u32 from = 0;;) {
            u32 r = NONE;
            for (u32 e = 0; e < nl; e++)
                if (n->landed[e].ring >= from && n->landed[e].ring < r) r = n->landed[e].ring;
            if (r == NONE) break;
            from = r + 1;
            if (n->ring[r].world) continue;
            u32 at = net_come(n, r);
            net_judge(n, p.contact, n->landed, nl, r, at);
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
    meet(n, r, at, n->learn);
    u32 c = place(n, r, at)->out;
    if (n->learn && (c == NONE || n->contact[c].n == 0)) pend_none(n, c == NONE ? net_contact(n, r, at) : c);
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
void net_frame(Net *n, const u32 *r, const u32 *at, u32 w, Spread *spread) {
    HELD_ADD(&n->frames, n->frames, 1u, "the frames heard");
    for (u32 i = 0; i < w; i++) n->ring[r[i]].brush = at[i], n->ring[r[i]].heard = n->frames;
    lose_way(n, NONE, 0);
    for (u32 j = 0; j < n->npend; j++) {
        u32 c = n->pend[j].contact;
        for (u32 e = n->pend[j].from; e < n->pend[j].from + n->pend[j].n; e++) {
            const Ring *g = &n->ring[n->pool[e].ring];
            if (g->heard == n->frames) net_wear(n, c, n->pool + e, 1, n->pool[e].ring, g->brush);
        }
        if (n->learn && n->contact[c].n == 0) spread(n, c, r, at, w), n->contact[c].changed++;
    }
    n->npend = n->npool = 0;
    fresh(n);
    for (u32 i = 0; i < w; i++) {
        HELD_ADD(&place(n, r[i], at[i])->lying, place(n, r[i], at[i])->lying, 1u, "a pile lying on a place");
        meet(n, r[i], at[i], n->learn);
        u32 c = place(n, r[i], at[i])->out;
        if (n->learn && (c == NONE || n->contact[c].n == 0)) pend_none(n, c == NONE ? net_contact(n, r[i], at[i]) : c);
    }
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
