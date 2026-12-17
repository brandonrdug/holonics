/* Grant one reader some of the other's share only when it has paid for
 * the distinction. A changed period starts a new comparison chart. */
#include "transport/hearing.h"
#include <stdlib.h>
#include <string.h>

static bool read_turn(void *self, const Met *raw, size_t n, size_t period, bool learn) {
    Hearing *h = self;
    Comparisons *c = &h->fit;
    c->ready = false;
    h->vote = (TurnVote){NONE, NONE, NONE, 0, 0};
    if (!period || n % period || !((n / period) >> 1 >> 1)) return false;
    if (c->chart.times != n/period || c->chart.channels != period) {
        if (!learn) return false;
        comparisons_free(c);
        comparisons_init(c, transport_chart(n/period,period), h->card);
        h->pooled = (Evidence){0}, h->tested = h->delay = 0;
        for (size_t i = 0; i < h->groups; i++) h->audition[i] = (Auditions){0};
        for (size_t i = 0; i < h->room; i++) h->by[i] = (Evidence){0};
    }
    h->x = room_for(h->x, &h->cap, n, sizeof *h->x);
    memset(h->counts, 0, h->kinds * sizeof *h->counts);
    h->grade = 0;
    for (size_t i = 0; i < n; i++) {
        if (raw[i].kind >= h->kinds) refuse("a turn past its levels");
        h->x[i] = raw[i].kind;
        h->grade += !h->counts[h->x[i]]++;
    }
    h->forecast = comparisons_read(c, h->x);
    if (!learn || h->rule == VOTE_FORCE) return false;
    if (h->rule == VOTE_LOCAL) {
        /* Infrequent groups get more trials per arrival. For group
         * count a at global tick t, wait floor(a bitlength(t)/t)
         * arrivals, with at least one step between blind questions. */
        h->audition = nought_for(h->audition,&h->groups,h->grade+1,sizeof *h->audition);
        Auditions *v = h->audition+h->grade;
        v->arrivals = hold_sum(v->arrivals,1,"local opportunities");
        if (v->delay) { v->delay--; return false; }
        size_t t = c->heard+1;
        size_t span = (size_t)((unsigned __int128)v->arrivals*hold_places(t)/t);
        v->delay = span ? span-1 : 0;
        return true;
    }
    /* One comparison at the start of each block of bitlength(t) turns.
     * Only the more expensive blind replay is thinned, never the learning. */
    if (h->delay) { h->delay--; return false; }
    h->delay = hold_places(c->heard + 1) - 1;
    return true;
}

static void answer_turn(void *self, size_t sym, size_t other, bool learn) {
    Hearing *h = self;
    Comparisons *c = &h->fit;
    if (!c->ready) return;
    if (!learn || sym == NONE) { c->ready = false; return; }
    if (other != NONE && h->forecast.winner != NONE) {
        bool ours = sym == h->forecast.winner, theirs = sym == other;
        h->by = nought_for(h->by, &h->room, h->grade+1, sizeof *h->by);
        witness(h->by+h->grade, ours, theirs);
        witness(&h->pooled, ours, theirs);
        h->tested++;
    }
    comparisons_hear(c, sym);
}

static bool share(void *self, size_t *mass, size_t n, size_t unsupported) {
    Hearing *h = self;
    if (!h->fit.ready || h->forecast.winner >= n) return false;
    size_t best = NONE;
    for (size_t i = 0; i < n; i++)
        if (mass[i] && (best == NONE || mass[best] < mass[i])) best = i;
    h->vote = (TurnVote){best, h->forecast.winner, h->forecast.potential, 0, unsupported};
    if (h->rule == VOTE_SHADOW) return false;
    if (unsupported > COMPARISON_UNIT) refuse("a silent share above unity");
    Evidence e = h->rule == VOTE_POOL ? h->pooled : h->grade < h->room ? h->by[h->grade] : (Evidence){0};
    if (h->rule == VOTE_STRICT && !preserve(e)) return false;
    /* A decisive result in either direction settles ownership. Until
     * then divide responsibility by the record on disagreements. */
    bool reserve = h->rule == VOTE_RESERVE || h->rule == VOTE_LOCAL;
    bool coverage = h->rule == VOTE_FRONTIER || reserve;
    bool decide = h->rule == VOTE_BOTH || coverage;
    bool conceding = decide && preserve((Evidence){.wins=e.losses, .losses=e.wins});
    if (conceding && !reserve) return false;
    size_t total = 0;
    for (size_t i = 0; i < n; i++) total = hold_sum(total,mass[i],"a turn's claims");
    if (!total) return false;
    size_t trials = hold_sum(e.wins,e.losses,"competing names");
    size_t grant = h->rule == VOTE_FORCE || (decide && preserve(e)) ? total :
        conceding ? 0 : (size_t)((unsigned __int128)total * (e.wins+1) / (trials+1+1));
    /* Reserve the part that had no witness to an exit even if the
     * figures earned all the supported part on earlier comparisons. */
    if (coverage) grant += (size_t)((unsigned __int128)(total-grant)*unsupported / COMPARISON_UNIT);
    if (conceding && !grant) return false;
    h->vote.granted = grant;
    Quota q = {total-grant,total,0};
    for (size_t i = 0; i < n; i++) mass[i] = quota_take(&q,mass[i]);
    mass[h->forecast.winner] += grant;
    if (q.phase) refuse("a turn's share did not close");
    return true;
}

TurnReader hearing_init(Hearing *h, size_t kinds, Card *card) {
    *h = (Hearing){.card=card, .kinds=kinds, .counts=nought(kinds,sizeof(size_t))};
    if (card) card_load(card,"transport",transport_lanes);
    return (TurnReader){h,read_turn,answer_turn,share};
}

void hearing_detach(Hearing *h) {
    comparisons_detach(&h->fit);
    h->card = NULL;
}

void hearing_free(Hearing *h) {
    comparisons_free(&h->fit);
    free(h->by), free(h->x), free(h->counts), free(h->audition);
    *h = (Hearing){0};
}
