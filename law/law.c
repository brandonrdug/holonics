/* law.c: the state and the one step (docs/THE_LAW.md). The line numbers in the comments are the law's. */
#include "law.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void *grow(void *p, u32 *cap, u32 need, size_t size) {
    if (need <= *cap) return p;
    u32 c = *cap ? *cap : 1;
    while (c < need) c *= 2;
    p = realloc(p, (size_t)c * size);
    if (!p) { fputs("law: out of memory\n", stderr); exit(1); }
    *cap = c;
    return p;
}

void net_init(Net *n, u32 learn) { memset(n, 0, sizeof *n); n->learn = learn; n->first = NONE; }

void net_free(Net *n) {
    for (u32 c = 0; c < n->ncontacts; c++) free(n->contact[c].reach);
    free(n->ring); free(n->place); free(n->contact); free(n->queue); free(n->landed); free(n->from); free(n->pend); free(n->pool);
    memset(n, 0, sizeof *n);
}

u32 net_ring(Net *n, u32 len, u32 brush, u32 world) {
    u32 r = n->nrings++;
    n->ring = grow(n->ring, &n->ringcap, n->nrings, sizeof *n->ring);
    n->ring[r] = (Ring){n->nplaces, len, brush, world, 0};
    n->place = grow(n->place, &n->placecap, n->nplaces + len, sizeof *n->place);
    for (u32 j = 0; j < len; j++) n->place[n->nplaces + j] = (Place){0, 0, NONE};
    n->nplaces += len;
    return r;
}

u32 net_contact(Net *n, u32 ring, u32 at) {
    u32 c = n->ncontacts++;
    n->contact = grow(n->contact, &n->contactcap, n->ncontacts, sizeof *n->contact);
    memset(&n->contact[c], 0, sizeof n->contact[c]);
    if (ring != NONE) n->place[n->ring[ring].base + at].out = c;
    return c;
}

void net_reach(Net *n, u32 c, u32 ring, u32 at, u32 depth) {
    Contact *k = &n->contact[c];
    k->reach = grow(k->reach, &k->cap, k->n + 1, sizeof *k->reach);
    k->reach[k->n++] = (Reach){ring, at, depth, 0, 0, 0, NONE};
}

static Place *place(Net *n, u32 r, u32 at) { return &n->place[n->ring[r].base + at]; }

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

/* Line 1. The pile is dealt one count at a time, in passes over the places reached, in order: a pass gives one count to each place
 * that has not yet taken as many in the round as its depth. The counts wait where they land. */
u32 net_deal(Net *n, u32 c, u32 k) {
    Contact *t = &n->contact[c];
    n->nlanded = 0;
    if (t->n == 0) return 0;
    n->landed = grow(n->landed, &n->landedcap, t->n, sizeof *n->landed);
    n->from = grow(n->from, &n->fromcap, t->n, sizeof *n->from);
    if (t->n == 1 && k && t->reach[0].depth) { /* one place takes every count of every pass: the pile lands whole */
        Reach *p = &t->reach[0];
        p->taken = p->taken + k > p->depth ? (p->taken + k - p->depth - 1) % p->depth + 1 : p->taken + k;
        place(n, p->ring, p->at)->wait += k, n->landed[0] = (Landing){p->ring, p->at, k};
        return n->nlanded = 1;
    }
    for (; k; k--) {
        u32 j = net_next(n, c);
        Reach *p = &t->reach[j];
        if (p->slot == NONE) { p->slot = n->nlanded; n->from[n->nlanded] = j; n->landed[n->nlanded++] = (Landing){p->ring, p->at, 0}; }
        n->landed[p->slot].count++;
        p->taken++;
        place(n, p->ring, p->at)->wait++;
        t->i = j + 1 == t->n ? 0 : j + 1;
    }
    for (u32 e = 0; e < n->nlanded; e++) t->reach[n->from[e]].slot = NONE;
    return n->nlanded;
}

/* Line 2. The brush moves one place on; its time is its arrivals. */
u32 net_come(Net *n, u32 r) {
    Ring *g = &n->ring[r];
    g->brush = (g->brush + 1) % g->len;
    g->arrivals++;
    return g->brush;
}

static void push(Net *n, u32 c, u32 k) {
    if (n->inflight == n->queuecap) {
        u32 old = n->queuecap;
        Pile *q = malloc((size_t)(old ? 2 * old : 16) * sizeof *q);
        if (!q) { fputs("law: out of memory\n", stderr); exit(1); }
        for (u32 j = 0; j < n->inflight; j++) q[j] = n->queue[(n->head + j) % old];
        free(n->queue);
        n->queue = q; n->head = 0; n->queuecap = old ? 2 * old : 16;
    }
    n->queue[(n->head + n->inflight++) % n->queuecap] = (Pile){c, k};
}

/* Lines 3 and 4. Whatever lies where the brush arrives has met it, landed now or waited, and leaves together as one pile by the
 * place's contact. On a rest it stays. */
void net_meet(Net *n, u32 r, u32 at) {
    Place *x = place(n, r, at);
    u32 m = x->lying + x->wait;
    x->lying = x->wait = 0;
    if (!m) return;
    if (x->out == NONE || n->contact[x->out].n == 0) { x->lying = m; return; }
    n->contact[x->out].passed += m;
    push(n, x->out, m);
}

static u32 find(const Contact *k, u32 ring, u32 at) {
    for (u32 j = 0; j < k->n; j++)
        if (k->reach[j].ring == ring && k->reach[j].at == at) return j;
    return NONE;
}

/* Lines 5 and 6, for the one contact c whose counts landed at l when the brush of ring r came to `at`. */
void net_judge(Net *n, u32 c, const Landing *l, u32 nl, u32 r, u32 at) {
    if (!n->learn) return;
    Contact *k = &n->contact[c];
    const Ring *g = &n->ring[r];
    for (u32 e = 0; e < nl; e++) {
        u32 j = l[e].ring == r ? find(k, r, l[e].at) : NONE;
        if (j == NONE) continue;
        Reach *p = &k->reach[j];
        k->changed++;
        if (g->world) {          /* the world's brush jumps: in step only where it came to the counts */
            if (l[e].at == at) p->depth++;
            else if (--p->depth == 0) let_go(k, j);
            continue;
        }
        u32 gap = (l[e].at + g->len - at) % g->len; /* counted forward from where the brush arrived */
        if (p->noted && p->gap == gap) p->depth++;
        else if (p->noted && --p->depth == 0) { let_go(k, j); continue; }
        p->gap = gap;
        p->noted = 1;
    }
    if (k->n == 0) {             /* line 6: a contact left holding no place reaches where the brush came */
        net_reach(n, c, r, at, 1);
        if (!g->world) { k->reach[0].gap = 0; k->reach[0].noted = 1; }
        k->changed++;
    }
}

void net_pend(Net *n, u32 c, u32 r) {
    u32 cnt = 0;
    for (u32 e = 0; e < n->nlanded; e++) cnt += n->landed[e].ring == r;
    n->pend = grow(n->pend, &n->pendcap, n->npend + 1, sizeof *n->pend);
    n->pool = grow(n->pool, &n->poolcap, n->npool + cnt, sizeof *n->pool);
    n->pend[n->npend++] = (Pending){c, n->npool, cnt};
    for (u32 e = 0; e < n->nlanded; e++)
        if (n->landed[e].ring == r) n->pool[n->npool++] = n->landed[e];
}

void net_world_sets(Net *n, u32 r, u32 at) {
    n->ring[r].brush = at;
    for (u32 j = 0; j < n->npend; j++) net_judge(n, n->pend[j].contact, n->pool + n->pend[j].from, n->pend[j].n, r, at);
    n->npend = n->npool = 0;
}

/* The step, for each pile in flight in the order it left. The rings a pile lands on are taken in the order they were made; a
 * landing on the boundary waits for the world's brush. */
void net_run(Net *n) {
    while (n->inflight) {
        Pile p = n->queue[n->head];
        n->head = (n->head + 1) % n->queuecap;
        n->inflight--;
        u32 nl = net_deal(n, p.contact, p.count);
        for (u32 from = 0;;) {
            u32 r = NONE;
            for (u32 e = 0; e < nl; e++)
                if (n->landed[e].ring >= from && n->landed[e].ring < r) r = n->landed[e].ring;
            if (r == NONE) break;
            from = r + 1;
            if (n->ring[r].world) {
                u32 e = 0;
                while (n->landed[e].ring != r) e++;
                n->first = n->landed[e].at;
                net_pend(n, p.contact, r);
                continue;
            }
            u32 at = net_come(n, r);
            net_judge(n, p.contact, n->landed, nl, r, at);
            net_meet(n, r, at);
        }
    }
}

void net_send(Net *n, u32 c, u32 k) { push(n, c, k); net_run(n); }

/* Listening. The world sets the boundary's brush on a symbol, which judges the landings that waited for it, and one new count
 * enters there. What waited on the symbol meets it and goes on with it. A symbol whose place holds no road keeps its pile and
 * reaches where the world next sets the brush: line 6, a rest that holds a pile taking its first contact. */
void net_hear(Net *n, u32 r, u32 at) {
    net_world_sets(n, r, at);
    place(n, r, at)->lying++;
    net_meet(n, r, at);
    u32 c = place(n, r, at)->out;
    if (n->learn && (c == NONE || n->contact[c].n == 0)) {
        if (c == NONE) c = net_contact(n, r, at);
        n->pend = grow(n->pend, &n->pendcap, n->npend + 1, sizeof *n->pend);
        n->pend[n->npend++] = (Pending){c, n->npool, 0};
    }
    net_run(n);
}

/* Writing. The world lets the brush go. The first of her counts to land sets it, and that symbol goes on as a heard symbol does,
 * without a new count. Nothing at the boundary is judged. She stops at a symbol whose pile stays. */
u32 net_write(Net *n, u32 r, u32 *out, u32 most) {
    u32 w = 0;
    for (n->npend = n->npool = 0; w < most && n->first != NONE; n->npend = n->npool = 0) {
        u32 at = n->first;
        n->first = NONE;
        n->ring[r].brush = at;
        out[w++] = at;
        net_meet(n, r, at);
        net_run(n);
    }
    return w;
}
