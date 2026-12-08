/* step.card.c: the wiring's steps on the card (wiring.h): lines 1, 5 and 6, a pile or a contact to a lane. The steps are wiring.h's
 * own, the ones the processor runs; no two lanes of a launch touch one contact, since a segment holds a contact once and orders and
 * wears are grouped by contact. A sum too wide for its word stops the launch, and the processor stops on it. */
#include "card/kernel.h"
#ifdef __NVPTX__
#define WIRE_REFUSE(what) CARD_STOP()
#endif
#include "step/wiring.h"

KERNEL step_orders(Orders o) {
    reg g = thread_index();
    if (g >= o.contacts) return;
    Wiring k = wire_get(&o.ws, o.W, o.contact[g]);
    wire_orders(&k, &o.s, o.R, o.order + o.from[g], o.from[g + 1] - o.from[g]);
    wire_set(&o.ws, o.W, o.contact[g], &k);
}

KERNEL step_deals(Deals d) {
    reg p = thread_index();
    if (p >= d.piles) return;
    Wiring k = wire_get(&d.ws, d.W, d.contact[p]);
    d.ln[p] = wire_word(wire_deal(&k, &d.s, d.R + (size_t)k.first * d.s.words, d.count[p], d.landed + d.lfrom[p], d.from + d.lfrom[p]), "a pile's landings");
    wire_set(&d.ws, d.W, d.contact[p], &k);
}

KERNEL step_judges(Judges j) {
    reg p = thread_index();
    if (p >= j.piles || !j.cn[p]) return;               /* a contact judged nowhere stays as it is */
    Wiring k = wire_get(&j.ws, j.W, j.contact[p]);
    for (reg e = j.cfrom[p]; e < j.cfrom[p] + j.cn[p]; e++) {
        const Brush *b = &j.came[e];
        if (j.learn) wire_judge(&k, &j.s, j.R + (size_t)k.first * j.s.words, j.landed + j.lfrom[p], j.ln[p], b->ring, b->len, b->world, b->at);
        j.after[e] = wire_view(&k);
    }
    wire_set(&j.ws, j.W, j.contact[p], &k);
    j.judged[p] = wire_view(&k);
}

KERNEL step_wears(Wears o) {
    reg g = thread_index();
    if (g >= o.contacts) return;
    Wiring k = wire_get(&o.ws, o.W, o.contact[g]);
    for (reg e = o.from[g]; e < o.from[g + 1]; e++) {
        const Landing *l = &o.seen[e];
        const Brush *b = &o.brush[l->ring];
        wire_wear(&k, &o.s, o.R + (size_t)k.first * o.s.words, l, 1, l->ring, b->len, b->world, b->at);
    }
    wire_set(&o.ws, o.W, o.contact[g], &k);
    o.view[g] = wire_view(&k);
}

KERNEL step_relays(Relays r) {
    reg j = thread_index();
    if (j < r.records) wire_relay(&r, j);
}

#ifndef __NVPTX__
#include "card/card.h"
CARD_RUN(step_orders, Orders)
CARD_RUN(step_deals, Deals)
CARD_RUN(step_judges, Judges)
CARD_RUN(step_wears, Wears)
CARD_RUN(step_relays, Relays)
const CardLane step_lanes[] = {
    {"step_orders", step_orders_lane}, {"step_deals", step_deals_lane}, {"step_judges", step_judges_lane},
    {"step_wears", step_wears_lane}, {"step_relays", step_relays_lane}, {NULL, NULL},
};
#endif
