/* places.c: the places' processor half (places.h). Where there is a card, the families, the tries and the rings live there: the
 * passage, the answer and the landmarks heard in it cross to it at each line the world answers, and only the class, the step and
 * what she writes come home. Without one, the processor runs the same lane steps one after another. */
#include "places/places.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { BLOCK = 128 };

static void *room(size_t n, size_t size) {
    void *p = calloc(n ? n : 1, size);
    if (!p) { fputs("places: no room\n", stderr); exit(1); }
    return p;
}

static void *on_card(u64 at) { return (void *)(uintptr_t)at; }

static void grow(u32 **at, u32 *cap, u32 need) {
    if (need <= *cap) return;
    u32 c = *cap ? *cap : 64;
    while (c < need) c *= 2;
    u32 *p = realloc(*at, (size_t)c * sizeof **at);
    if (!p) { fputs("places: no room\n", stderr); exit(1); }
    *at = p, *cap = c;
}

static u64 rows(const Places *s) { return (u64)s->k * s->nl; }

void pl_init(Places *s, u32 k, u32 roads, u32 force, const u32 *given, u32 ngiven, Card *card) {
    memset(s, 0, sizeof *s);
    if (k > PL_TURN) { fputs("places: a symbol is a byte, so at most 256 are met\n", stderr); exit(1); }
    s->k = k, s->nl = k + roads, s->force = force, s->given = given ? 0 : PL_NONE, s->card = card;
    s->cls = s->unit = s->step = s->last = s->newline = PL_NONE;
    for (u32 x = 0; x <= PL_TURN; x++) s->index[x] = PL_NONE;
    s->sym = room(k, sizeof *s->sym), s->road = room((size_t)k * k, sizeof *s->road), s->roads = room(2 * (size_t)roads, sizeof *s->roads);
    for (u64 e = 0; e < (u64)k * k; e++) s->road[e] = PL_NONE;
    u64 fam = (u64)s->nl * k * k * 2, ring = (u64)k * (2 * k + 1);
    s->fam = room(fam, sizeof *s->fam), s->tried = room(rows(s) * PL_READS, sizeof *s->tried), s->agree = room(rows(s) * PL_RW, sizeof *s->agree);
    s->lead = room(rows(s) * PL_RW * PL_LEADW, sizeof *s->lead), s->tail = room(rows(s) * PL_RW * 2, sizeof *s->tail);
    s->ring = room(ring, sizeof *s->ring), s->held = room(k, sizeof *s->held), s->givens = room(ngiven, sizeof *s->givens);
    for (u64 e = 0; e < fam; e += 2) s->fam[e] = PL_NONE;
    for (u64 e = 0; e < rows(s) * PL_RW; e++) s->lead[e * PL_LEADW] = s->tail[2 * e] = PL_NONE;
    s->ngiven = ngiven;
    if (given) {                       /* candidate 0: the ring given; its symbols take their places as they are met */
        memcpy(s->givens, given, (size_t)ngiven * sizeof *given);
        s->ring[0] = ngiven, s->step = 0;
        for (u32 j = 0; j < k; j++) s->ring[1 + j] = PL_NONE, s->ring[1 + k + j] = PL_NONE;
    }
    if (!card) return;
    s->dfam = card_alloc(card, fam * sizeof(u32)), s->dtried = card_alloc(card, rows(s) * PL_READS * sizeof(u32));
    s->dagree = card_alloc(card, rows(s) * PL_RW * sizeof(u32)), s->dlead = card_alloc(card, rows(s) * PL_RW * PL_LEADW * sizeof(u32));
    s->dtail = card_alloc(card, rows(s) * PL_RW * 2 * sizeof(u32)), s->dring = card_alloc(card, ring * sizeof(u32));
    s->droads = card_alloc(card, (2 * (size_t)roads + 1) * sizeof(u32)), s->dheld = card_alloc(card, (size_t)k * sizeof(u32));
    card_put(card, s->dfam, s->fam, fam * sizeof(u32)), card_put(card, s->dtried, s->tried, rows(s) * PL_READS * sizeof(u32));
    card_put(card, s->dagree, s->agree, rows(s) * PL_RW * sizeof(u32));
    card_put(card, s->dlead, s->lead, rows(s) * PL_RW * PL_LEADW * sizeof(u32));
    card_put(card, s->dtail, s->tail, rows(s) * PL_RW * 2 * sizeof(u32)), card_put(card, s->dring, s->ring, ring * sizeof(u32));
}

void pl_free(Places *s) {
    if (s->card) {
        card_wait(s->card);
        u64 at[] = {s->dfam, s->dtried, s->dagree, s->dlead, s->dtail, s->dring, s->droads, s->dheld, s->dout, s->dscratch, s->dlist,
                    s->dp, s->da};
        for (u32 j = 0; j < sizeof at / sizeof *at; j++)
            if (at[j]) card_free(s->card, at[j]);
    }
    free(s->sym), free(s->road), free(s->roads), free(s->fam), free(s->tried), free(s->agree), free(s->lead), free(s->tail);
    free(s->ring), free(s->held), free(s->givens), free(s->out), free(s->scratch), free(s->list), free(s->pos), free(s->p);
    free(s->prompt), free(s->a), free(s->pass);
    memset(s, 0, sizeof *s);
}

static u32 symbol(Places *s, u32 x) {
    if (s->index[x] != PL_NONE) return s->index[x];
    if (s->nseen == s->k) { fprintf(stderr, "places: more than %u symbols met\n", s->k); exit(1); }
    s->sym[s->nseen] = x;
    for (u32 j = 0; j < s->ngiven; j++)
        if (s->givens[j] == x) {
            s->ring[1 + j] = s->nseen, s->ring[1 + s->k + s->nseen] = j;
            if (s->card) card_put(s->card, s->dring, s->ring, (2 * (size_t)s->k + 1) * sizeof(u32));
        }
    if (x == '\n') s->newline = s->nseen;
    return s->index[x] = s->nseen++;
}

/* A road's landmark; taken when first met if `take`, else PL_NONE where never met. */
static u32 road(Places *s, u32 a, u32 b, u32 take) {
    if (a == PL_NONE || b == PL_NONE) return PL_NONE;
    u32 *at = &s->road[(u64)a * s->k + b];
    if (*at != PL_NONE || !take) return *at;
    if (s->nroads == s->nl - s->k) { fprintf(stderr, "places: more than %u roads met\n", s->nl - s->k); exit(1); }
    s->roads[2 * s->nroads] = a, s->roads[2 * s->nroads + 1] = b;
    if (s->card) card_put(s->card, s->droads + 2 * (u64)s->nroads * sizeof(u32), s->roads + 2 * s->nroads, 2 * sizeof(u32));
    return *at = s->k + s->nroads++;
}

/* The landmarks heard in p[0..n), in the order first heard, a symbol before the road ending on it, each with the symbol beyond its
 * last place: into s->list, their number. */
static u32 listed(Places *s, const u32 *p, u32 n, u32 take) {
    if (!s->pos) {
        s->pos = room(s->nl, sizeof *s->pos);
        for (u32 l = 0; l < s->nl; l++) s->pos[l] = PL_NONE;
    }
    u32 m = 0;
    grow(&s->list, &s->listcap, 4 * n + 2);
    for (u32 i = 1; i < n; i++) {
        u32 ls[2] = {p[i], i >= 2 ? road(s, p[i - 1], p[i], take) : PL_NONE}, beyond[2] = {p[i - 1], i >= 2 ? p[i - 2] : PL_NONE};
        for (u32 j = 0; j < 2; j++) {
            u32 l = ls[j];
            if (l == PL_NONE) continue;
            if (s->pos[l] == PL_NONE) s->pos[l] = m, s->list[2 * m] = l, m++;
            s->list[2 * s->pos[l] + 1] = beyond[j];
        }
    }
    for (u32 i = 0; i < m; i++) s->pos[s->list[2 * i]] = PL_NONE;
    return m;
}

static PlLanes lanes(Places *s, const u32 *p, u32 np, u32 nlist) {
    u32 force = s->force == PL_NONE ? PL_NONE : s->index[s->force] == PL_NONE ? PL_NONE - 1 : s->index[s->force];   /* a step
                                                    * taken whatever it misses, by its place; one never met is no candidate */
    PlLanes L = {s->fam, s->tried, s->agree, s->lead, s->tail, s->ring, s->out, s->scratch, p, s->a, s->list, s->roads, s->held,
                 s->k, s->nl, np, s->na, nlist, np ? p[np - 1] : PL_NONE, s->na ? s->a[s->na - 1] : PL_NONE, s->newline, s->cls,
                 s->unit, s->nheld, s->step, force, s->given, 0, np + 11};
    u32 each = 2 * (np + 1) + 3 * (np + 8) + 2 * s->k, outs = (nlist + 1) * (np + 11) + s->k;
    grow(&s->out, &s->outcap, outs), grow(&s->scratch, &s->scratchcap, each);
    L.out = s->out, L.scratch = s->scratch;
    if (!s->card) return L;
    /* on the card every lane has its own scratch: the most lanes a launch here has are k times the list */
    u64 lanes_ = (u64)s->k * (nlist ? nlist : 1);
    size_t sneed = lanes_ * each * sizeof(u32), oneed = (size_t)outs * sizeof(u32), ioneed = (size_t)(4 * np + 2 * s->na + 8) * sizeof(u32);
    if (sneed > s->scratchroom) {
        if (s->dscratch) card_free(s->card, s->dscratch);
        s->dscratch = card_alloc(s->card, sneed), s->scratchroom = sneed;
    }
    if (oneed > s->outroom) {
        if (s->dout) card_free(s->card, s->dout);
        s->dout = card_alloc(s->card, oneed), s->outroom = oneed;
    }
    if (ioneed > s->ioroom) {
        if (s->dp) card_free(s->card, s->dp), card_free(s->card, s->da), card_free(s->card, s->dlist);
        s->dp = card_alloc(s->card, ioneed), s->da = card_alloc(s->card, ioneed), s->dlist = card_alloc(s->card, ioneed), s->ioroom = ioneed;
    }
    if (np) card_put(s->card, s->dp, p, (size_t)np * sizeof(u32));
    if (s->na) card_put(s->card, s->da, s->a, (size_t)s->na * sizeof(u32));
    if (nlist) card_put(s->card, s->dlist, s->list, 2 * (size_t)nlist * sizeof(u32));
    PlLanes C = {on_card(s->dfam), on_card(s->dtried), on_card(s->dagree), on_card(s->dlead), on_card(s->dtail), on_card(s->dring),
                 on_card(s->dout), on_card(s->dscratch), on_card(s->dp), on_card(s->da), on_card(s->dlist), on_card(s->droads),
                 on_card(s->dheld), L.k, L.nl, L.np, L.na, L.nlist, L.w, L.y, L.newline, L.cls, L.unit, L.nheld, L.step, L.force,
                 L.given, each, L.outs};
    return C;
}

/* A launch of `n` lanes of a step: on the card, or here one lane after another. */
static void run(Places *s, const char *kernel, void (*lane)(const PlLanes *, u32), PlLanes *L, u32 n) {
    if (!n) return;
    if (!s->card) {
        for (u32 v = 0; v < n; v++) lane(L, v);
        return;
    }
    void *args[] = {L};
    card_launch(s->card, kernel, (n + BLOCK - 1) / BLOCK, n < BLOCK ? n : BLOCK, args);
}

/* A word of the lanes' outputs: here, or brought home from the card. */
static u32 fetched(Places *s, u64 word) {
    u32 v;
    if (!s->card) return s->out[word];
    card_wait(s->card), card_get(s->card, &v, s->dout + word * sizeof(u32), sizeof v);
    return v;
}

/* The world has written its answer to the passage the last turn closed, to its line's end. */
static void settle(Places *s) {
    const u32 *p = s->prompt;
    u32 np = s->nprompt;
    s->records++;
    if (np < 2 || !s->na) return;
    u32 nlist = listed(s, p, np - 1, 1);
    if (s->cls == PL_NONE && s->given == PL_NONE) {
        PlLanes L = lanes(s, p, np, nlist);
        run(s, "pl_gathers", pl_gather_lane, &L, nlist);
        run(s, "pl_units", pl_unit_lane, &L, nlist);
        for (u32 i = 0; i < nlist; i++) {
            u32 e = fetched(s, i);
            if (e == PL_NONE) continue;
            s->cls = s->list[2 * i], s->unit = e, s->at_class = s->records;
            if (s->card) card_get(s->card, s->fam + ((u64)s->cls * s->k + e) * s->k * 2, s->dfam + ((u64)s->cls * s->k + e) * s->k * 2 * sizeof(u32), (size_t)s->k * 2 * sizeof(u32));
            PlLanes H = lanes(s, p, np, 0);
            H.fam = s->fam;
            s->nheld = pl_held(&H, s->cls, e, s->held);
            if (s->card) card_put(s->card, s->dheld, s->held, (size_t)s->k * sizeof(u32));
            return;
        }
        return;
    }
    if (s->cls != PL_NONE)
        for (u32 i = 0; i < nlist; i++)
            if (s->list[2 * i] == s->cls) {
                s->list[0] = s->list[2 * i], s->list[1] = s->list[2 * i + 1];
                PlLanes L = lanes(s, p, np, 1);
                run(s, "pl_gathers", pl_gather_lane, &L, 1);
                break;
            }
    nlist = listed(s, p, np, 1);
    PlLanes L = lanes(s, p, np, nlist);
    if (s->cls != PL_NONE) run(s, "pl_cycles", pl_cycle_lane, &L, s->k);
    run(s, "pl_tries", pl_try_lane, &L, s->k * nlist);
    run(s, "pl_steps", pl_step_lane, &L, 1);
    u32 g = fetched(s, 0);
    if (g != PL_NONE && g != s->step) s->step = g, s->at_ring = s->records;
}

void pl_hear(Places *s, u32 x) {
    if (x == PL_TURN) {
        grow(&s->prompt, &s->promptcap, s->np + 1);
        if (s->np) memcpy(s->prompt, s->p, (size_t)s->np * sizeof *s->p);
        s->nprompt = s->np, s->np = 0, s->answering = 1, s->na = 0;
        return;
    }
    u32 slot = symbol(s, x);
    grow(&s->p, &s->cap, s->np + 1);
    s->p[s->np++] = slot;
    if (!s->answering) return;
    if (x == '\n') {
        settle(s);
        s->answering = 0;
    } else {
        grow(&s->a, &s->acap, s->na + 1);
        s->a[s->na++] = slot;
    }
}

u32 pl_write(Places *s, const u32 *prompt, u32 n, u32 *out, u32 most) {
    if (s->step == PL_NONE) return PL_NONE;
    u32 np = n ? s->np + n : s->nprompt;
    grow(&s->pass, &s->passcap, np + 1);
    if (n) {
        if (s->np) memcpy(s->pass, s->p, (size_t)s->np * sizeof *s->p);
        for (u32 i = 0; i < n; i++) s->pass[s->np + i] = prompt[i] <= PL_TURN ? s->index[prompt[i]] : PL_NONE;
    } else if (np)
        memcpy(s->pass, s->prompt, (size_t)np * sizeof *s->p);
    u32 nlist = listed(s, s->pass, np, 0);      /* a symbol or road never met is not listed: it was never tried */
    PlLanes L = lanes(s, s->pass, np, nlist);
    run(s, "pl_writes", pl_write_lane, &L, nlist);
    run(s, "pl_picks", pl_pick_lane, &L, 1);
    u32 i = fetched(s, (u64)nlist * L.outs);
    if (i == PL_NONE) return PL_NONE;
    u32 row[3];
    for (u32 j = 0; j < 3; j++) row[j] = fetched(s, (u64)i * L.outs + j);
    u32 l = s->list[2 * i], rw = row[1], nd = row[2], o = 0;
    u64 c = ((u64)s->step * s->nl + l) * PL_RW + rw;
    u32 lead[PL_LEADW], tail[2], ring[1 + 2 * 256];
    if (s->card) {
        card_get(s->card, lead, s->dlead + c * PL_LEADW * sizeof(u32), sizeof lead);
        card_get(s->card, tail, s->dtail + c * 2 * sizeof(u32), sizeof tail);
        card_get(s->card, ring, s->dring + (u64)s->step * (2 * s->k + 1) * sizeof(u32), (2 * (size_t)s->k + 1) * sizeof(u32));
    } else {
        memcpy(lead, s->lead + c * PL_LEADW, sizeof lead), memcpy(tail, s->tail + c * 2, sizeof tail);
        memcpy(ring, s->ring + (u64)s->step * (2 * s->k + 1), (2 * (size_t)s->k + 1) * sizeof(u32));
    }
    for (u32 j = 0; lead[0] != PL_NONE && j < lead[0] && o < most; j++) out[o++] = s->sym[lead[1 + j]];
    for (u32 j = 0; j < nd && o < most; j++) out[o++] = s->sym[ring[1 + fetched(s, (u64)i * L.outs + 3 + j)]];
    if (o < most) out[o++] = s->sym[tail[0]];
    return o;
}

static void home(Places *s, u32 *to, u64 at, u64 word, u64 n) {
    if (s->card) card_wait(s->card), card_get(s->card, to + word, at + word * sizeof(u32), n * sizeof(u32));
}

u32 pl_tried(Places *s, u32 g, u32 l, u32 reading) {
    u64 e = ((u64)g * s->nl + l) * PL_READS + reading;
    home(s, s->tried, s->dtried, e, 1);
    return s->tried[e];
}

u32 pl_agreed(Places *s, u32 g, u32 l, u32 rw) {
    u64 e = ((u64)g * s->nl + l) * PL_RW + rw;
    home(s, s->agree, s->dagree, e, 1);
    return s->agree[e];
}

u32 pl_candidate(Places *s, u32 g, u32 *ring) {
    u64 e = (u64)g * (2 * s->k + 1);
    home(s, s->ring, s->dring, e, 2 * (u64)s->k + 1);
    for (u32 j = 0; j < s->ring[e]; j++) ring[j] = s->sym[s->ring[e + 1 + j]];
    return s->ring[e];
}

u32 pl_way_of(Places *s, u32 l) {
    if (s->step == PL_NONE) return PL_NONE;
    u32 best = 0, a[PL_RW];
    for (u32 rw = 0; rw < PL_RW; rw++) a[rw] = pl_agreed(s, s->step, l, rw);
    for (u32 rw = 1; rw < PL_RW; rw++)
        if (a[rw] > a[best]) best = rw;
    u32 t = pl_tried(s, s->step, l, pl_rw_reading(best));
    return t && a[best] == t ? best : PL_NONE;
}
