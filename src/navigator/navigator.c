/* navigator.c: the navigators' processor half (navigator.h). Where there is a card, the lanes live there and only the arrival's
 * symbol, the stands and the ring's units cross to it; a trigger's lanes come home for its instance and its entry, the rest when
 * the processor reads them (an experiment's report). Without one, the processor runs the same lane steps one after another. The
 * instances, their junctions, the keys and the entry are small lists, kept here. */
#include "navigator/navigator.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { BLOCK = 128 };

static void *room(size_t n, size_t size) {
    void *p = calloc(n, size);
    if (!p) { fputs("navigator: no room\n", stderr); exit(1); }
    return p;
}

static void *on_card(u64 at) { return (void *)(uintptr_t)at; }

static void refuse(void) { fputs("navigator: a depth too deep for its word\n", stderr); exit(1); }

void nav_init(Navs *n, u32 k, u32 d, u32 meet, Card *card) {
    memset(n, 0, sizeof *n);
    n->k = k, n->d = d, n->lanes = 2 * k * k, n->meet = meet, n->card = card;
    u64 table = (u64)n->lanes * (k + 1), junctions = (u64)n->lanes * k;
    for (u32 x = 0; x <= NAV_TURN; x++) n->index[x] = NAV_NONE;
    n->sym = room(k, sizeof *n->sym), n->stand = room(k, sizeof *n->stand), n->unit = room(d, sizeof *n->unit);
    n->depth = room(n->lanes, sizeof *n->depth), n->walk = room(n->lanes, sizeof *n->walk), n->at = room(n->lanes, sizeof *n->at);
    n->read = room(n->lanes, sizeof *n->read), n->landed = room(n->lanes, sizeof *n->landed), n->hits = room(n->lanes, sizeof *n->hits);
    n->closed = room(n->lanes, sizeof *n->closed);
    n->to = room(table, sizeof *n->to), n->held = room(table, sizeof *n->held);
    n->member = room(n->lanes, sizeof *n->member), n->feat = room(n->lanes, sizeof *n->feat), n->open = room(k, sizeof *n->open);
    n->key = room(n->lanes, sizeof *n->key), n->jwalk = room(junctions, sizeof *n->jwalk), n->jdepth = room(junctions, sizeof *n->jdepth);
    n->slice = room(4 * k, sizeof *n->slice), n->pile = room(2 * k, sizeof *n->pile), n->entry = n->got = NAV_NONE;
    for (u32 j = 0; j < k; j++) n->stand[j] = NAV_NONE;
    for (u32 j = 0; j < d; j++) n->unit[j] = NAV_NONE;
    for (u32 v = 0; v < n->lanes; v++) n->depth[v] = n->key[v] = 1, n->walk[v] = n->at[v] = n->landed[v] = NAV_NONE;
    for (u64 e = 0; e < table; e++) n->to[e] = NAV_NONE, n->held[e] = 1;
    for (u64 e = 0; e < junctions; e++) n->jwalk[e] = NAV_NONE;
    if (!card) return;
    size_t lane = (size_t)n->lanes * sizeof(u32), each = (size_t)table * sizeof(u32);
    n->ddepth = card_alloc(card, lane), n->dwalk = card_alloc(card, lane), n->dat = card_alloc(card, lane);
    n->dread = card_alloc(card, lane), n->dhits = card_alloc(card, lane), n->dclosed = card_alloc(card, lane);
    n->dlanded = card_alloc(card, lane), n->dto = card_alloc(card, each), n->dheld = card_alloc(card, each);
    n->dstand = card_alloc(card, (size_t)k * sizeof(u32)), n->dunit = card_alloc(card, (size_t)d * sizeof(u32));
    n->drefused = card_alloc(card, sizeof(u32));
    u32 none = 0;
    card_put(card, n->ddepth, n->depth, lane), card_put(card, n->dwalk, n->walk, lane), card_put(card, n->dat, n->at, lane);
    card_put(card, n->dread, n->read, lane), card_put(card, n->dhits, n->hits, lane), card_put(card, n->dclosed, n->closed, lane);
    card_put(card, n->dlanded, n->landed, lane), card_put(card, n->dto, n->to, each), card_put(card, n->dheld, n->held, each);
    card_put(card, n->drefused, &none, sizeof none);
}

void nav_free(Navs *n) {
    if (n->card) {
        u64 *at[] = {&n->ddepth, &n->dwalk, &n->dat, &n->dread, &n->dlanded, &n->dhits, &n->dclosed, &n->dto, &n->dheld, &n->dstand,
                     &n->dunit, &n->drefused};
        card_wait(n->card);
        for (u32 j = 0; j < sizeof at / sizeof *at; j++) card_free(n->card, *at[j]);
    }
    free(n->sym), free(n->stand), free(n->unit), free(n->depth), free(n->walk), free(n->at), free(n->read), free(n->landed);
    free(n->hits), free(n->closed), free(n->to), free(n->held), free(n->member), free(n->feat), free(n->open), free(n->key), free(n->jwalk);
    free(n->jdepth), free(n->slice), free(n->pile);
    memset(n, 0, sizeof *n);
}

u32 nav_symbol(Navs *n, u32 x) {
    if (n->index[x] != NAV_NONE) return n->index[x];
    if (n->nseen == n->k) { fprintf(stderr, "navigator: more than %u symbols met\n", n->k); exit(1); }
    n->sym[n->nseen] = x;
    return n->index[x] = n->nseen++;
}

static void launch(Navs *n, const char *kernel, void *operands) {
    void *args[] = {operands};
    card_launch(n->card, kernel, (n->lanes + BLOCK - 1) / BLOCK, BLOCK, args);
}

void nav_judge(Navs *n, u32 x) {
    u32 refused = 0;
    if (n->card) {
        NavJudge j = {on_card(n->ddepth), on_card(n->dwalk), on_card(n->dread), on_card(n->dlanded), on_card(n->dhits), on_card(n->dclosed),
                      on_card(n->dto), on_card(n->dheld), on_card(n->drefused), n->k, nav_symbol(n, x), n->entry, n->lanes};
        launch(n, "nav_judges", &j);
        return;
    }
    NavJudge j = {n->depth, n->walk, n->read, n->landed, n->hits, n->closed, n->to, n->held, &refused, n->k, nav_symbol(n, x), n->entry,
                  n->lanes};
    for (u32 v = 0; v < n->lanes; v++) nav_judge_lane(&j, v);
    if (refused) refuse();
}

/* Trigger s's 2k lanes of one field, as they stand, into half `half` of the slice where they live on the card. */
static const u32 *lanes_of(Navs *n, const u32 *here, u64 there, u32 s, u32 half) {
    u32 w2 = 2 * n->k;
    if (!n->card) return here + (u64)s * w2;
    card_wait(n->card);
    card_get(n->card, n->slice + half * w2, there + (u64)s * w2 * sizeof(u32), w2 * sizeof(u32));
    return n->slice + half * w2;
}

/* Trigger s was heard again: its last instance is resolved. The winner is the member whose walk closed right longest, the first
 * among equals, if any closed right. Each read keys s one deeper where its junction reached the winner, one shallower (to nought)
 * where not, judged on this instance before the junction is: so every read of s is judged on the same instances. A junction is a
 * contact reaching one navigator: deeper where it reached the winner, shallower where not; founded, or worn to nought, it reaches
 * the winner. */
static void resolve(Navs *n, u32 s) {
    u32 w2 = 2 * n->k, best = NAV_NONE;
    u64 base = (u64)s * w2;
    const u32 *hits = lanes_of(n, n->hits, n->dhits, s, 0), *closed = lanes_of(n, n->closed, n->dclosed, s, 1);
    for (u32 w = 0; w < w2; w++)
        if (n->member[base + w] && closed[w] && (best == NAV_NONE || hits[w] > hits[best])) best = w;
    if (best == NAV_NONE || !hits[best]) return;
    u32 winner = (u32)(base + best);
    for (u32 w = 0; w < w2; w++) {
        if (n->feat[base + w] == NAV_NONE) continue;
        u64 j = (base + w) * n->k + n->feat[base + w];
        u32 right = n->jwalk[j] == winner, *key = &n->key[base + w];
        if (right && (*key == UINT32_MAX || n->jdepth[j] == UINT32_MAX)) refuse();
        if (right) ++*key;
        else if (*key) --*key;
        if (n->jwalk[j] == NAV_NONE || (!right && n->jdepth[j] == 1)) n->jwalk[j] = winner, n->jdepth[j] = 1;
        else if (right) n->jdepth[j]++;
        else n->jdepth[j]--;
    }
}

/* The entered navigator keeps the entry while it lands, but not over a turn. With none entered, each read of s deals its depth at
 * s onto the navigator its confirmed junction (depth two or more) reaches, if that one landed; the largest pile enters, the first
 * among equals. A pile keeps one more than its deal, so a deal of nought still enters. */
static void enter(Navs *n, u32 s, u32 turn) {
    u32 w2 = 2 * n->k, best = NAV_NONE;
    u64 base = (u64)s * w2, *pile = n->pile;
    const u32 *landed = lanes_of(n, n->landed, n->dlanded, s, 0);
    if (turn) n->entry = NAV_NONE;
    if (n->entry != NAV_NONE) {
        if (n->entry >= base && n->entry < base + w2) n->got = landed[n->entry - base];
        else if (n->card) card_get(n->card, &n->got, n->dlanded + (u64)n->entry * sizeof(u32), sizeof(u32));
        else n->got = n->landed[n->entry];
        if (n->got != NAV_NONE) return;
        n->entry = NAV_NONE;
    }
    memset(pile, 0, w2 * sizeof *pile);
    for (u32 w = 0; w < w2; w++) {
        if (n->feat[base + w] == NAV_NONE) continue;
        u64 j = (base + w) * n->k + n->feat[base + w];
        if (n->jwalk[j] == NAV_NONE || n->jdepth[j] < 2 || landed[n->jwalk[j] - base] == NAV_NONE) continue;
        pile[n->jwalk[j] - base] += (u64)n->key[base + w] + !pile[n->jwalk[j] - base];
    }
    for (u32 w = 0; w < w2; w++)
        if (pile[w] && (best == NAV_NONE || pile[w] > pile[best])) best = w;
    if (best != NAV_NONE) n->entry = (u32)(base + best), n->got = landed[best];
}

void nav_arrive(Navs *n, u32 x, u32 before, u32 heard) {
    u32 s = nav_symbol(n, x), turn = x == NAV_TURN, w2 = 2 * n->k;
    u64 base = (u64)s * w2;
    if (heard && n->open[s]) resolve(n, s);
    for (u32 w = 0; w < w2; w++) {        /* the instance: each landmark's navigator set, and her read beside its place in its hand */
        u32 a = w >> 1, back = w & 1, from = n->stand[a];
        n->member[base + w] = from != NAV_NONE;
        n->feat[base + w] = from == NAV_NONE ? NAV_NONE : n->unit[nav_step(from, back, n->d)];
    }
    n->open[s] = 1;
    if (n->card) {
        card_put(n->card, n->dstand, n->stand, (size_t)n->k * sizeof(u32));
        card_put(n->card, n->dunit, n->unit, (size_t)n->d * sizeof(u32));
        NavArrive a = {on_card(n->ddepth), on_card(n->dwalk), on_card(n->dat), on_card(n->dread), on_card(n->dlanded), on_card(n->dhits),
                       on_card(n->dclosed), on_card(n->dto), on_card(n->dstand), on_card(n->dunit), n->k, n->d, s, before, n->lanes,
                       turn, n->meet};
        launch(n, "nav_arrives", &a);
    } else {
        NavArrive a = {n->depth, n->walk, n->at, n->read, n->landed, n->hits, n->closed, n->to, n->stand, n->unit, n->k, n->d, s, before,
                       n->lanes, turn, n->meet};
        for (u32 v = 0; v < n->lanes; v++) nav_arrive_lane(&a, v);
    }
    n->stand[s] = before;
    enter(n, s, turn);
}

void nav_home(Navs *n) {
    if (!n->card) return;
    u32 refused = 0;
    size_t lane = (size_t)n->lanes * sizeof(u32), each = (size_t)n->lanes * (n->k + 1) * sizeof(u32);
    card_wait(n->card);
    card_get(n->card, &refused, n->drefused, sizeof refused);
    if (refused) refuse();
    card_get(n->card, n->depth, n->ddepth, lane), card_get(n->card, n->landed, n->dlanded, lane);
    card_get(n->card, n->to, n->dto, each), card_get(n->card, n->held, n->dheld, each);
}

u32 nav_entered(Navs *n) { return n->entry == NAV_NONE || n->got == n->k ? NAV_NONE : n->sym[n->got]; }
