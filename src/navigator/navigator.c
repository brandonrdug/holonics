/* navigator.c: the navigators' processor half (navigator.h). Where there is a card, the lanes, the instances, their junctions and
 * the entry live there: only the arrival's symbol and the stands, units, fresh marks and first places that changed cross to it, and
 * nothing comes home but what she writes and what an experiment reports. Without one, the processor runs the same lane steps one
 * after another. */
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
    n->k = k, n->d = d, n->lanes = 8 * k * k, n->meet = meet, n->card = card;
    u64 table = (u64)n->lanes * (k + 1), junctions = (u64)n->lanes * k, paces = (u64)n->lanes * k;
    for (u32 x = 0; x <= NAV_TURN; x++) n->index[x] = NAV_NONE;
    n->sym = room(k, sizeof *n->sym), n->posted = room(3 * k + d, sizeof *n->posted), n->stand = room(k, sizeof *n->stand);
    n->fresh = room(k, sizeof *n->fresh), n->first = room(k, sizeof *n->first);
    n->unit = room(d, sizeof *n->unit);
    n->depth = room(n->lanes, sizeof *n->depth), n->walk = room(n->lanes, sizeof *n->walk), n->at = room(n->lanes, sizeof *n->at);
    n->span = room(n->lanes, sizeof *n->span), n->lo = room(n->lanes, sizeof *n->lo), n->hi = room(n->lanes, sizeof *n->hi);
    n->tick = room(n->lanes, sizeof *n->tick), n->pace = room(paces, sizeof *n->pace), n->pdepth = room(paces, sizeof *n->pdepth);
    n->read = room(n->lanes, sizeof *n->read), n->place = room(n->lanes, sizeof *n->place);
    n->landed = room(n->lanes, sizeof *n->landed), n->hits = room(n->lanes, sizeof *n->hits);
    n->closed = room(n->lanes, sizeof *n->closed);
    n->to = room(table, sizeof *n->to), n->held = room(table, sizeof *n->held);
    n->feat = room(n->lanes, sizeof *n->feat), n->open = room(k, sizeof *n->open);
    n->jwalk = room(junctions, sizeof *n->jwalk), n->jdepth = room(junctions, sizeof *n->jdepth), n->pile = room(8 * k, sizeof *n->pile);
    n->active = room(n->lanes, sizeof *n->active), n->listed = room(n->lanes, sizeof *n->listed);
    n->entry[0] = n->entry[1] = n->entry[2] = NAV_NONE;
    for (u32 j = 0; j < 3 * k + d; j++) n->posted[j] = j < k + d || j >= 2 * k + d ? NAV_NONE : 0;   /* fresh marks at nought */
    for (u32 j = 0; j < k; j++) n->stand[j] = n->first[j] = NAV_NONE;
    for (u32 j = 0; j < d; j++) n->unit[j] = NAV_NONE;
    for (u32 v = 0; v < n->lanes; v++)
        n->depth[v] = 1, n->walk[v] = n->at[v] = n->landed[v] = n->feat[v] = n->tick[v] = NAV_NONE;
    for (u64 e = 0; e < paces; e++) n->pace[e] = n->pdepth[e] = 1;
    for (u64 e = 0; e < table; e++) n->to[e] = NAV_NONE, n->held[e] = 1;
    for (u64 e = 0; e < junctions; e++) n->jwalk[e] = NAV_NONE;
    if (!card) return;
    size_t lane = (size_t)n->lanes * sizeof(u32), each = (size_t)table * sizeof(u32), junction = (size_t)junctions * sizeof(u32);
    u64 *at[] = {&n->ddepth, &n->dwalk, &n->dat, &n->dspan, &n->dlo, &n->dhi, &n->dread, &n->dplace, &n->dtick, &n->dhits, &n->dclosed,
                 &n->dlanded, &n->dfeat, &n->dpace, &n->dpdepth};
    u32 *from[] = {n->depth, n->walk, n->at, n->span, n->lo, n->hi, n->read, n->place, n->tick, n->hits, n->closed, n->landed, n->feat,
                   n->pace, n->pdepth};
    for (u32 j = 0; j < sizeof at / sizeof *at; j++) {
        size_t size = j < 13 ? lane : (size_t)paces * sizeof(u32);
        *at[j] = card_alloc(card, size), card_put(card, *at[j], from[j], size);
    }
    n->dto = card_alloc(card, each), n->dheld = card_alloc(card, each);
    n->djwalk = card_alloc(card, junction), n->djdepth = card_alloc(card, junction);
    n->dwords = card_alloc(card, (size_t)(3 * k + d) * sizeof(u32)), n->drefused = card_alloc(card, sizeof(u32));
    n->dentry = card_alloc(card, sizeof n->entry), n->dpile = card_alloc(card, 8 * (size_t)k * sizeof(u64));
    u32 none = 0;
    card_put(card, n->dto, n->to, each), card_put(card, n->dheld, n->held, each);
    card_put(card, n->djwalk, n->jwalk, junction), card_put(card, n->djdepth, n->jdepth, junction);
    card_put(card, n->dwords, n->posted, (size_t)(3 * k + d) * sizeof(u32)), card_put(card, n->drefused, &none, sizeof none);
    card_put(card, n->dentry, n->entry, sizeof n->entry);
}

void nav_free(Navs *n) {
    if (n->card) {
        u64 *at[] = {&n->ddepth, &n->dwalk, &n->dat, &n->dspan, &n->dlo, &n->dhi, &n->dread, &n->dplace, &n->dlanded, &n->dtick, &n->dhits,
                     &n->dclosed, &n->dpace, &n->dpdepth, &n->dto, &n->dheld, &n->dwords, &n->drefused, &n->dfeat, &n->djwalk,
                     &n->djdepth, &n->dentry, &n->dpile};
        card_wait(n->card);
        for (u32 j = 0; j < sizeof at / sizeof *at; j++) card_free(n->card, *at[j]);
    }
    free(n->sym), free(n->posted), free(n->stand), free(n->fresh), free(n->first), free(n->unit), free(n->depth), free(n->walk);
    free(n->at), free(n->read);
    free(n->place), free(n->span), free(n->lo), free(n->hi), free(n->tick), free(n->pace), free(n->pdepth);
    free(n->landed), free(n->hits), free(n->closed), free(n->to), free(n->held), free(n->feat), free(n->open);
    free(n->jwalk), free(n->jdepth), free(n->pile), free(n->active), free(n->listed);
    memset(n, 0, sizeof *n);
}

u32 nav_symbol(Navs *n, u32 x) {
    if (n->index[x] != NAV_NONE) return n->index[x];
    if (n->nseen == n->k) { fprintf(stderr, "navigator: more than %u symbols met\n", n->k); exit(1); }
    n->sym[n->nseen] = x;
    return n->index[x] = n->nseen++;
}

static void launch(Navs *n, const char *kernel, void *operands, u32 lanes) {
    void *args[] = {operands};
    card_launch(n->card, kernel, (lanes + BLOCK - 1) / BLOCK, lanes < BLOCK ? lanes : BLOCK, args);
}

void nav_judge(Navs *n, u32 x) {
    u32 refused = 0;
    if (n->card) {
        NavJudge j = {on_card(n->ddepth), on_card(n->dwalk), on_card(n->dread), on_card(n->dlanded), on_card(n->dhits), on_card(n->dclosed),
                      on_card(n->dto), on_card(n->dheld), on_card(n->dpace), on_card(n->dpdepth), on_card(n->drefused), on_card(n->dtick),
                      on_card(n->dentry), n->k, nav_symbol(n, x), n->lanes};
        launch(n, "nav_judges", &j, n->lanes);
        return;
    }
    NavJudge j = {n->depth,  n->walk,   n->read, n->landed, n->hits,  n->closed, n->to,           n->held,
                  n->pace,   n->pdepth, &refused, n->tick,  n->entry, n->k,      nav_symbol(n, x), n->lanes};
    for (u32 i = 0; i < n->nactive; i++) nav_judge_lane(&j, n->active[i]);   /* a lane that landed is listed */
    if (refused) refuse();
}

/* The stands, units, fresh marks and first places that changed since the card was last told, posted before the arrival's lanes;
 * more than a post holds go whole. */
static void post(Navs *n) {
    NavPost p = {on_card(n->dwords), 0, {0}, {0}};
    u32 whole = 0;
    for (u32 j = 0; j < 3 * n->k + n->d; j++) {
        u32 now = j < n->k ? n->stand[j] : j < n->k + n->d ? n->unit[j - n->k] : j < 2 * n->k + n->d ? n->fresh[j - n->k - n->d]
                                                                                                     : n->first[j - 2 * n->k - n->d];
        if (now == n->posted[j]) continue;
        n->posted[j] = now;
        if (p.n == NAV_POSTS) whole = 1;
        else p.at[p.n] = j, p.value[p.n++] = now;
    }
    if (whole) card_put(n->card, n->dwords, n->posted, (size_t)(3 * n->k + n->d) * sizeof(u32));
    else if (p.n) launch(n, "nav_posts", &p, 1);
}

void nav_arrive(Navs *n, u32 x, u32 before, u32 heard) {
    u32 s = nav_symbol(n, x), turn = x == NAV_TURN, refused = 0, resolve = heard && n->open[s];
    n->open[s] = 1;
    if (n->card) {
        u32 *stand = on_card(n->dwords), *unit = stand + n->k, *fresh = unit + n->d, *first = fresh + n->k;
        post(n);
        NavResolve r = {on_card(n->dhits), on_card(n->dclosed), stand, unit, on_card(n->dfeat), on_card(n->djwalk),
                        on_card(n->djdepth), on_card(n->drefused), n->k, n->d, s, resolve, 0, NAV_NONE};
        launch(n, "nav_resolves", &r, 8 * n->k);
        NavArrive a = {on_card(n->ddepth), on_card(n->dwalk), on_card(n->dat), on_card(n->dspan), on_card(n->dlo), on_card(n->dhi),
                       on_card(n->dread), on_card(n->dplace), on_card(n->dlanded), on_card(n->dtick), on_card(n->dhits),
                       on_card(n->dclosed), on_card(n->dto), stand, fresh, first, unit, on_card(n->dpace), n->k, n->d, s, before,
                       n->lanes, turn, n->meet};
        launch(n, "nav_arrives", &a, n->lanes);
        NavEnter e = {on_card(n->dlanded), on_card(n->dplace), on_card(n->dfeat), on_card(n->djwalk), on_card(n->djdepth),
                      on_card(n->dentry), on_card(n->dpile), n->k, s, turn};
        launch(n, "nav_enters", &e, 1);
    } else {
        NavResolve r = {n->hits, n->closed, n->stand, n->unit, n->feat, n->jwalk, n->jdepth, &refused, n->k, n->d, s, resolve, 1, NAV_NONE};
        if (resolve) r.best = nav_winner(&r);   /* once, not once a lane */
        for (u32 w = 0; w < 8 * n->k; w++) nav_resolve_lane(&r, w);
        if (refused) refuse();
        NavArrive a = {n->depth, n->walk, n->at, n->span, n->lo, n->hi, n->read, n->place, n->landed, n->tick, n->hits, n->closed, n->to,
                       n->stand, n->fresh, n->first, n->unit, n->pace, n->k, n->d, s, before, n->lanes, turn, n->meet};
        u32 from = 8 * s * n->k, kept = 0;   /* the lanes listed (walking, or holding a landing) and the trigger's own: no other lane
                                              * moves, so only these are stepped, and those still walking or holding stay listed */
        for (u32 v = from; v < from + 8 * n->k; v++)
            if (!n->listed[v]) n->listed[v] = 1, n->active[n->nactive++] = v;
        for (u32 i = 0; i < n->nactive; i++) {
            u32 v = n->active[i];
            nav_arrive_lane(&a, v);
            if (n->walk[v] != NAV_NONE || n->landed[v] != NAV_NONE) n->active[kept++] = v;
            else n->listed[v] = 0;
        }
        n->nactive = kept;
        NavEnter e = {n->landed, n->place, n->feat, n->jwalk, n->jdepth, n->entry, n->pile, n->k, s, turn};
        nav_enter_lane(&e, 0);
    }
    n->stand[s] = before;
    if (!n->fresh[s]) n->first[s] = before;   /* where s was first read since the world last let go */
    if (turn) memset(n->fresh, 0, n->k * sizeof *n->fresh);   /* the world let go: nothing is heard since */
    else n->fresh[s] = 1;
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

u32 nav_entered(Navs *n) {
    if (n->card) card_wait(n->card), card_get(n->card, n->entry, n->dentry, sizeof n->entry);
    return n->entry[0] == NAV_NONE || n->entry[1] == n->k ? NAV_NONE : n->sym[n->entry[1]];
}
