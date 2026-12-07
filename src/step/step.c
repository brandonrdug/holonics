/* step.c: the state and the one step (docs/THE_LAW.md). The line numbers in the comments are the law's. */
#include "step.h"

#include <stdio.h>
#include <stdlib.h>
#include <stdbit.h>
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

void net_init(Net *n, u32 learn) {
    memset(n, 0, sizeof *n);
    n->learn = learn, n->regions = net_regions, n->crew = net_crew, n->ncores = crew_size(net_crew);
    n->core = calloc(n->ncores, sizeof *n->core);
    if (!n->core) { fputs("step: out of memory\n", stderr); exit(1); }
    for (u32 t = 0; t < n->ncores; t++) n->core[t].turn = NONE;
}

void net_free(Net *n) {
    for (u32 c = 0; c < n->ncontacts; c++) free(n->contact[c].reach);
    for (u32 r = 0; r < n->nrings; r++) count_free(&n->ring[r].turns), free(n->ring[r].wait), free(n->ring[r].road);
    for (u32 t = 0; t < n->ncores; t++)
        free(n->core[t].landed), free(n->core[t].from), free(n->core[t].go), free(n->core[t].out), free(n->core[t].born), free(n->core[t].made);
    free(n->core); free(n->order); free(n->key); free(n->byte);
    free(n->ring); free(n->place); free(n->contact); free(n->queue); free(n->pend); free(n->pool); free(n->seen); free(n->seg); free(n->lpool); free(n->came);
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

static int now_waits(const Net *n, u32 r) { return !n->defer || (n->defer == 1 && n->ring[r].world); } /* else at its turn */

static void land(Net *n, Core *h, u32 c, u32 j) { /* one count of contact c lands on its reach j */
    Reach *p = &n->contact[c].reach[j];
    if (p->slot == NONE) { p->slot = h->nlanded; h->from[h->nlanded] = j; h->landed[h->nlanded++] = (Landing){p->ring, p->at, 0}; }
    h->landed[p->slot].count++;
    p->taken++;
    if (now_waits(n, p->ring)) wait_on(&n->ring[p->ring], place(n, p->ring, p->at), c, 1);
}

/* Line 1. The pile is dealt one count at a time, in passes over the places reached, in order: a pass gives one count to each place
 * that has not yet taken as many in the round as its depth. Places taken at one moment have no order: they take their counts of a
 * pass together, and a remainder too few for them waits at the contact for its next pile. The counts wait where they land. */
static u32 deal(Net *n, Core *h, u32 c, u32 k) {
    Contact *t = &n->contact[c];
    h->nlanded = 0;
    if (t->n == 0) return 0;                     /* a contact holding no place deals nothing: the pile is where it was */
    HELD_ADD(&k, k, t->held, "a pile");
    t->held = 0;
    h->landed = grow(h->landed, &h->landedcap, t->n, sizeof *h->landed);
    h->from = grow(h->from, &h->fromcap, t->n, sizeof *h->from);
    if (t->n == 1 && k && t->reach[0].depth) { /* one place takes every count of every pass: the pile lands whole */
        Reach *p = &t->reach[0];
        u64 t = (u64)p->taken + k;               /* the round wraps here: a place takes its depth a round */
        p->taken = t > p->depth ? (u32)((t - p->depth - 1) % p->depth + 1) : (u32)t;
        if (now_waits(n, p->ring)) wait_on(&n->ring[p->ring], place(n, p->ring, p->at), c, k);
        h->landed[0] = (Landing){p->ring, p->at, k};
        return h->nlanded = 1;
    }
    while (k) {
        u32 j = net_next(n, c), a = j, b = j, m = 0;
        while (a && t->reach[a - 1].moment == t->reach[j].moment) a--;
        while (b < t->n && t->reach[b].moment == t->reach[j].moment) b++;
        for (u32 e = a; e < b; e++) m += t->reach[e].taken < t->reach[e].depth;
        if (k < m || !m) break;
        for (u32 e = a; e < b; e++)
            if (t->reach[e].taken < t->reach[e].depth) land(n, h, c, e);
        k -= m;
        t->i = b == t->n ? 0 : b;
    }
    t->held = k;
    for (u32 e = 0; e < h->nlanded; e++) t->reach[h->from[e]].slot = NONE;
    return h->nlanded;
}

u32 net_deal(Net *n, u32 c, u32 k) { return deal(n, n->core, c, k); }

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
static View look(const Net *n, const Core *h, u32 o) {
    const Contact *k = &n->contact[o];
    if (h->turn == NONE || k->seg != n->segno || !n->seg[k->turn].cn) return view(k);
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
        if (v.has) {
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
    if (plain && !v.has) x->lying = plain;
    else if (plain) h->go[ng++] = (Going){x->out, plain, v.deepest};
    qsort(h->go, ng, sizeof *h->go, by_depth);   /* the deepest road first, then the order the roads were made */
    for (u32 j = 0; j < ng; j++) {
        if (h->keep) {                           /* a split meet: the pile joins the queue in order when every part has met */
            h->out = grow(h->out, &h->outcap, h->nout + 1, sizeof *h->out);
            h->out[h->nout++] = (Leaving){h->go[j].contact, h->go[j].count, h->key, r, j};
            continue;
        }
        Contact *o = &n->contact[h->go[j].contact];
        HELD_ADD(&o->passed, o->passed, h->go[j].count, "the counts a road passed");
        push(n, h->go[j].contact, h->go[j].count);
    }
}

void net_meet(Net *n, u32 r, u32 at) { meet(n, n->core, r, at, 0); }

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
            n->came[e].after = view(&n->contact[s->pile.contact]);
        }
        s->judged = view(&n->contact[s->pile.contact]);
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
                                           "lose", "group", "wear", "frame_meet", "commit"};

static u64 clock_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (u64)t.tv_sec * 1000000000u + (u64)t.tv_nsec;
}

static void spent(Net *n, u32 phase, u64 *since) {  /* the time since `since` goes to the phase; `since` becomes now */
    u64 now = clock_ns();
    n->spent[phase] += now - *since, *since = now;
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
            HELD_ADD(&nl, nl, n->contact[s->pile.contact].n, "a segment's landings");
            S++;
        }
        n->nseg = S;
        n->lpool = grow(n->lpool, &n->lpoolcap, nl, sizeof *n->lpool);
        n->defer = 2;
        spent(n, NET_QUEUE, &t);
        crew_run(n->crew, S, deal_part, n);         /* line 1, each contact on its own */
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
            if (s->cn) s->before = view(&n->contact[s->pile.contact]);
        }
        n->rings += nrings;
        spent(n, NET_PEND, &t);
        crew_run(n->crew, S, judge_part, n);        /* lines 5 and 6, each contact on its own, its rings in order */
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
        for (u32 j = 0; j < nout; j++) {
            Contact *o = &n->contact[all[j].contact];
            HELD_ADD(&o->passed, o->passed, all[j].count, "the counts a road passed");
            push(n, all[j].contact, all[j].count);
        }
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
typedef struct { Net *n; const u32 *r, *at; u32 w; Spread *spread; } Frame;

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
            if (n->learn && n->contact[p->contact].n == 0) f->spread(n, p->contact, f->r, f->at, f->w), n->contact[p->contact].changed++;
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
    crew_run(n->crew, groups, wear_part, &f);
    spent(n, NET_WEAR, &t);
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
        if (n->learn && (c == NONE || n->contact[c].n == 0)) pend_none(n, c == NONE ? net_contact(n, r[i], at[i]) : c);
    }
    for (u32 t = 0; t < n->ncores; t++) n->core[t].nborn = 0;
    for (u32 t = 0; t < n->ncores; t++) {
        Core *h = &n->core[t];
        for (u32 j = 0; j < h->nout; j++) {
            Contact *o = &n->contact[h->out[j].contact];
            HELD_ADD(&o->passed, o->passed, h->out[j].count, "the counts a road passed");
            push(n, h->out[j].contact, h->out[j].count);
        }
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
