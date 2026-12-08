/* navigator.c: the navigators' processor half (navigator.h). Where there is a card, the lanes live there and only the arrival's
 * symbol, the stands and the ring's units cross to it; depths and landings come home when the processor reads them (writing, and
 * an experiment's report). Without one, the processor runs the same lane steps one after another. */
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

void nav_init(Navs *n, u32 k, u32 d, u32 meet, Card *card) {
    memset(n, 0, sizeof *n);
    n->k = k, n->d = d, n->lanes = 2 * k * k, n->meet = meet, n->card = card;
    u64 table = (u64)n->lanes * (k + 1);
    for (u32 x = 0; x <= NAV_TURN; x++) n->index[x] = NAV_NONE;
    n->sym = room(k, sizeof *n->sym), n->stand = room(k, sizeof *n->stand), n->unit = room(d, sizeof *n->unit);
    n->depth = room(n->lanes, sizeof *n->depth), n->walk = room(n->lanes, sizeof *n->walk), n->at = room(n->lanes, sizeof *n->at);
    n->read = room(n->lanes, sizeof *n->read), n->landed = room(n->lanes, sizeof *n->landed);
    n->to = room(table, sizeof *n->to), n->held = room(table, sizeof *n->held);
    for (u32 j = 0; j < k; j++) n->stand[j] = NAV_NONE;
    for (u32 j = 0; j < d; j++) n->unit[j] = NAV_NONE;
    for (u32 v = 0; v < n->lanes; v++) n->depth[v] = 1, n->walk[v] = n->at[v] = n->landed[v] = NAV_NONE;
    for (u64 e = 0; e < table; e++) n->to[e] = NAV_NONE, n->held[e] = 1;
    if (!card) return;
    size_t lane = (size_t)n->lanes * sizeof(u32), each = (size_t)table * sizeof(u32);
    n->ddepth = card_alloc(card, lane), n->dwalk = card_alloc(card, lane), n->dat = card_alloc(card, lane);
    n->dread = card_alloc(card, lane);
    n->dlanded = card_alloc(card, lane), n->dto = card_alloc(card, each), n->dheld = card_alloc(card, each);
    n->dstand = card_alloc(card, (size_t)k * sizeof(u32)), n->dunit = card_alloc(card, (size_t)d * sizeof(u32));
    n->drefused = card_alloc(card, sizeof(u32));
    u32 none = 0;
    card_put(card, n->ddepth, n->depth, lane), card_put(card, n->dwalk, n->walk, lane), card_put(card, n->dat, n->at, lane);
    card_put(card, n->dread, n->read, lane);
    card_put(card, n->dlanded, n->landed, lane), card_put(card, n->dto, n->to, each), card_put(card, n->dheld, n->held, each);
    card_put(card, n->drefused, &none, sizeof none);
}

void nav_free(Navs *n) {
    if (n->card) {
        u64 *at[] = {&n->ddepth, &n->dwalk, &n->dat, &n->dread, &n->dlanded, &n->dto, &n->dheld, &n->dstand, &n->dunit,
                     &n->drefused};
        card_wait(n->card);
        for (u32 j = 0; j < sizeof at / sizeof *at; j++) card_free(n->card, *at[j]);
    }
    free(n->sym), free(n->stand), free(n->unit), free(n->depth), free(n->walk), free(n->at), free(n->read), free(n->landed);
    free(n->to), free(n->held);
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
        NavJudge j = {on_card(n->ddepth), on_card(n->dwalk), on_card(n->dread), on_card(n->dlanded), on_card(n->dto), on_card(n->dheld),
                      on_card(n->drefused), n->k, nav_symbol(n, x), n->lanes};
        launch(n, "nav_judges", &j);
        return;
    }
    NavJudge j = {n->depth, n->walk, n->read, n->landed, n->to, n->held, &refused, n->k, nav_symbol(n, x), n->lanes};
    for (u32 v = 0; v < n->lanes; v++) nav_judge_lane(&j, v);
    if (refused) { fputs("navigator: a depth too deep for its word\n", stderr); exit(1); }
}

void nav_arrive(Navs *n, u32 x, u32 before) {
    u32 s = nav_symbol(n, x), turn = x == NAV_TURN;
    if (n->card) {
        card_put(n->card, n->dstand, n->stand, (size_t)n->k * sizeof(u32));
        card_put(n->card, n->dunit, n->unit, (size_t)n->d * sizeof(u32));
        NavArrive a = {on_card(n->ddepth), on_card(n->dwalk), on_card(n->dat), on_card(n->dread), on_card(n->dlanded), on_card(n->dto),
                       on_card(n->dstand), on_card(n->dunit), n->k, n->d, s, before, n->lanes, turn, n->meet};
        launch(n, "nav_arrives", &a);
    } else {
        NavArrive a = {n->depth, n->walk, n->at, n->read, n->landed, n->to, n->stand, n->unit, n->k, n->d, s, before, n->lanes, turn,
                       n->meet};
        for (u32 v = 0; v < n->lanes; v++) nav_arrive_lane(&a, v);
    }
    n->stand[s] = before;
}

void nav_home(Navs *n) {
    if (!n->card) return;
    u32 refused = 0;
    size_t lane = (size_t)n->lanes * sizeof(u32), each = (size_t)n->lanes * (n->k + 1) * sizeof(u32);
    card_wait(n->card);
    card_get(n->card, &refused, n->drefused, sizeof refused);
    if (refused) { fputs("navigator: a depth too deep for its word\n", stderr); exit(1); }
    card_get(n->card, n->depth, n->ddepth, lane), card_get(n->card, n->landed, n->dlanded, lane);
    card_get(n->card, n->to, n->dto, each), card_get(n->card, n->held, n->dheld, each);
}

u32 nav_deepest(Navs *n) {
    u32 best = NAV_NONE;
    if (n->card) {
        size_t lane = (size_t)n->lanes * sizeof(u32);
        card_wait(n->card);
        card_get(n->card, n->depth, n->ddepth, lane), card_get(n->card, n->landed, n->dlanded, lane);
    }
    for (u32 v = 0; v < n->lanes; v++)
        if (n->landed[v] != NAV_NONE && n->landed[v] != n->k && (best == NAV_NONE || n->depth[v] > n->depth[best])) best = v;
    return best == NAV_NONE ? NAV_NONE : n->sym[n->landed[best]];
}
