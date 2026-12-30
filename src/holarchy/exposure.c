/* Local time and the cost of changing a forecast. See research/READERS.md (contacts, clocks and the second reader). */
#include "holarchy/exposure.h"

/* The register projects some intervals out. Around a surviving
 * adjacent return xx we know counts of bxx and xxb. Even with
 * the sides exchanged as unfavourably as possible, at least their
 * excess over xx have b on both sides. Use different centres x
 * as separate witnesses. */
size_t exposure_rest(size_t K, const size_t *pair, const size_t *tri, const bool *prior) {
    size_t best = 0, winner = NONE, strongest = 0;
    size_t lower_all = 0, upper = 0, other = 0, leader = NONE;
    for (size_t b = 0; b < K; b++) {
        size_t low = 0, high = 0, peak = 0;
        for (size_t x = 0; x < K; x++) {
            if (b == x) continue;
            size_t count = pair[x*K+x];
            if (!count) continue;
            size_t left = tri[(b*K+x)*K+x], right = tri[(x*K+x)*K+b];
            if (left > count || right > count) refuse("a return outside its pair");
            size_t sure = left > count-right ? left-(count-right) : 0;
            low += sure, high += left < right ? left : right;
            if (sure > peak) peak = sure;
        }
        lower_all += low;
        if (low > best) best = low, winner = b, strongest = peak;
        if (high > upper) other = upper, upper = high, leader = b;
        else if (high > other) other = high;
    }
    if (winner == NONE) return NONE;
    /* Charge one whole centre and the width of the total. A new
     * rest must beat every rival's upper bound. A standing proposal
     * survives only with more guaranteed closures than all rivals
     * together can guarantee. */
    size_t room = best-strongest, cost = hold_places(lower_all);
    if (room <= cost) return NONE;
    if (room-cost > (leader == winner ? other : upper)) return winner;
    return prior && prior[winner] && room-cost > lower_all-best ? winner : NONE;
}

/* A second forecast pays for a change from the first at a receiver's own
 * clock. The new account begins at 1. Its value is bounded above by the
 * likelihood ratio since it began, measured in complete binary places and
 * a lower bound on the remaining fraction. A negative excursion starts a
 * new account. Each possible starting tick j has an address of length
 * 2 bitlength(j). The current tick always pays at least that much. */
bool warrant_step(Warrant *w, size_t incumbent, size_t alternative) {
    size_t unit = (size_t)1 << HOLD_FRACTION;
    if (!incumbent || incumbent >= unit || !alternative || alternative >= unit) refuse("an unpriced alternative");
    w->tick = hold_sum(w->tick, 1, "a local clock");
    if (incumbent == alternative || (!w->places && !w->lower && alternative < incumbent)) return false;
    size_t lower = w->lower ? w->lower : unit;
    /* unit <= x < 2 unit^3. Renormalise only towards a smaller
     * claim, including the first step after a change of direction. */
    size_t x = lower * unit * alternative / incumbent;
    size_t high = hold_places(x) - 1, n = w->places + high;
    if (n < HOLD_FRACTION + HOLD_FRACTION) {
        w->places = w->lower = 0;
        return false;
    }
    w->places = n - (HOLD_FRACTION + HOLD_FRACTION);
    w->lower = x >> (high - HOLD_FRACTION);
    if (w->places < hold_places(w->tick) * (1 + 1)) return false;
    w->places = w->lower = 0;
    return true;
}

size_t exposure_prior(Tube observed, size_t prior) {
    size_t unit = (size_t)1 << HOLD_FRACTION;
    if (!prior || prior >= unit) refuse("a closed prior");
    size_t n = hold_sum(observed.carried, observed.missed, "an observed contact");
    if (!n) return prior;
    size_t den = hold_sum(n, 1 + 1, "the two possible continuations");
    size_t q;
    if (observed.carried <= (SIZE_MAX >> HOLD_FRACTION) &&
        observed.carried * unit <= SIZE_MAX - (prior + prior))
        q = (observed.carried * unit + prior + prior) / den;
    else
        q = (size_t)(((unsigned __int128)observed.carried * unit + prior + prior) / den);
    return q ? q : 1;
}

size_t exposure_rate(size_t hits, size_t n) {
    if (hits > n) refuse("more returns than observations");
    Tube observed = {.carried=hits,.missed=n-hits};
    return exposure_prior(observed, (size_t)1 << (HOLD_FRACTION-1));
}

static size_t returned(size_t p, size_t y) {
    return y ? p : ((size_t)1 << HOLD_FRACTION) - p;
}

size_t exposure_share(size_t rate, size_t mass, size_t wave) {
    size_t unit = (size_t)1 << HOLD_FRACTION;
    if (!wave || mass > wave || rate >= unit) refuse("an invalid exposure");
    unsigned __int128 target = (unsigned __int128)rate * wave;
    unsigned __int128 present = (unsigned __int128)mass * unit;
    return target > present ? (size_t)((target-present)/(wave-mass)) : 0;
}

bool review_step(Review *v, size_t usual, size_t alternative) {
    bool before = v->revise;
    if (warrant_step(&v->clock,before ? alternative : usual,before ? usual : alternative))
        v->revise = !before;
    return before;
}

size_t reviewed(Reviews *v, size_t received, size_t revised, size_t world) {
    size_t unit = (size_t)1 << HOLD_FRACTION;
    if (!received || !revised || received >= unit || revised >= unit || (world != NONE && world > 1))
        refuse("a review with a closed exit");
    bool right = received > unit-received;
    size_t depth = hold_places(right ? unit-received : received);
    Review *cell = &v->by[right][depth];
    size_t chosen = cell->revise ? revised : received;
    if (world != NONE) (void)review_step(cell,returned(received,world),returned(revised,world));
    return chosen;
}

Offer exchange_offer(Exchange *e, bool reverse, enum ExchangeRule rule, size_t world, Offer parent) {
    if (rule == NO_EXCHANGE) return parent;
    if (world != NONE && world > 1) refuse("a nonbinary exchange");
    Tube *b = &e->both, *c = e->side+reverse;
    Review *test = e->test+reverse;
    size_t full = hold_sum(b->carried,b->missed,"a shared return");
    size_t own = hold_sum(c->carried,c->missed,"a directed return");
    size_t pooled = exposure_rate(b->carried,full), separate = exposure_rate(c->carried,own);
    bool split = rule == EXCHANGE_DIRECTED ||
        ((rule == EXCHANGE_EARNED || rule == EXCHANGE_SHARED_TIME) && test->revise);
    Tube a = split ? *c : *b;
    size_t n = split ? own : full, quote = split ? separate : pooled;
    /* Even a prediction of absence can pay to refine the address.
     * Its entitlement to move the wave is a separate question. */
    bool use = !parent.rate || e->refine.revise;
    if (world != NONE) {
        size_t unit = (size_t)1 << HOLD_FRACTION;
        if (full && parent.rate)
            (void)review_step(&e->refine,returned(parent.rate,world),returned(quote,world));
        /* Naming a possible beginning in the shared stream is dearer
         * than naming it in the subsequence of a rare orientation.
         * Only this side's observed events change its evidence. */
        if (rule == EXCHANGE_SHARED_TIME) test->clock.tick = full;
        (void)review_step(test,world ? pooled : unit-pooled,world ? separate : unit-separate);
        if (world) b->carried++, c->carried++;
        else b->missed++, c->missed++;
    }
    bool ready = a.carried > a.missed && a.carried-a.missed > hold_places(n);
    return use ? (Offer){quote,ready} : parent;
}

size_t exchange_rate(Exchange *e, bool reverse, enum ExchangeRule rule, size_t world) {
    Offer x = exchange_offer(e,reverse,rule,world,(Offer){0});
    return x.ready ? x.rate : 0;
}

/* Compare the two quoted masses of the realised outcome. The law is
 * the same for a single cut and a partition with many siblings. */
static bool compare_rates(Exposure *s, Distinction *a, bool detail,
                          size_t inherited, size_t local, size_t recent) {
    if (detail) {
        size_t before = a->open ? local : inherited, other = a->open ? inherited : local;
        if (warrant_step(&a->clock,before,other)) {
            a->open = !a->open;
            if (a->open) s->opened++;
            else s->closed++;
        }
    } else a->clock.tick = hold_sum(a->clock.tick,1,"a source crossing");
    /* A candidate founded after a loss can replace historical counts
     * by paying for its start on this same clock. */
    bool renew = warrant_step(&a->renewal,local,recent);
    a->n++, a->new_n++;
    if (renew) a->n = a->new_n, s->renewed++;
    if (!a->renewal.lower) a->new_n = 0;
    return renew;
}

size_t exposure_path(const Exposure *s, const size_t *key, size_t n, size_t *nodes) {
    if (!s->address.n_nodes) return 0;
    size_t k = 0, len = 0;
    for (size_t i = 0; ; i++) {
        nodes[len++] = k;
        if (i == n) break;
        k = runs_find(&s->address, k, key[i]);
        if (k == NONE) break;
    }
    return len;
}

size_t exposure_along(Exposure *s, const size_t *key, size_t n, size_t world, size_t *depth,
                      const size_t *nodes, size_t n_nodes, size_t snap_nodes) {
    if (world != NONE && world > 1) refuse("a return outside a binary cut");
    bool learn = world != NONE;
    size_t k = 0, rate = (size_t)1 << (HOLD_FRACTION - 1), d = 0;
    if (learn && !s->address.n_nodes) runs_init(&s->address, 0);
    if (!s->address.n_nodes) {
        if (depth) *depth = 0;
        return rate;
    }
    bool exact_miss = s->address.n_nodes == snap_nodes;
    /* A finer forecast is priced even when every intervening cut lost.
     * One new address per observation, so a rare event cannot grow an
     * entire chain. The world is read only after selecting the rate. */
    for (size_t i = 0; ; i++) {
        if (k >= s->room) s->by = nought_for(s->by, &s->room, k+1, sizeof *s->by);
        Distinction *a = s->by + k;
        size_t used = a->clock.tick;
        size_t local = a->n ? exposure_rate(a->hits, a->n) : ((size_t)1 << (HOLD_FRACTION - 1));
        bool keep = !i || a->open;
        size_t before = keep ? local : rate;
        if (keep) d = i;
        if (learn) {
            size_t recent = (a->new_n == a->n && a->new_hits == a->hits) ? local
                          : (a->new_n ? exposure_rate(a->new_hits, a->new_n) : ((size_t)1 << (HOLD_FRACTION - 1)));
            bool renew = compare_rates(s,a,i != 0,returned(rate,world),returned(local,world),returned(recent,world));
            a->hits += world, a->new_hits += world;
            if (renew) a->hits = a->new_hits;
            if (!a->renewal.lower) a->new_hits = 0;
        }
        rate = before;
        if (i == n || (i && !used)) break;
        if (i + 1 < n_nodes) { k = nodes[i + 1]; continue; }
        /* Exhaustion can withhold a new distinction. A present child
         * and all coarser accounts still receive this observation. */
        bool grow = learn && (!s->limit || s->address.n_nodes < s->limit);
        if (!grow && exact_miss && n_nodes && i + 1 == n_nodes) break;
        k = grow ? runs_child(&s->address, k, key[i], 0) : runs_find(&s->address, k, key[i]);
        if (k == NONE) break;
    }
    if (depth) *depth = d;
    return rate;
}

size_t exposure(Exposure *s, const size_t *key, size_t n, size_t world, size_t *depth) {
    return exposure_along(s, key, n, world, depth, NULL, 0, 0);
}

void exposure_free(Exposure *s) {
    runs_free(&s->address);
    free(s->by);
    *s = (Exposure){0};
}

void exposure_io(Io *io, Exposure *s) {
    Runs *r = &s->address;
    if (!io->out) runs_drop_column(r);
    io_word(io,"exposure");
    io_size(io,&s->limit), io_size(io,&s->opened), io_size(io,&s->closed), io_size(io,&s->renewed);
    io_run(io,&r->node,&r->n_nodes,&r->node_cap,sizeof *r->node);
    io_run(io,&r->kid,&r->n_kid,&r->kid_cap,sizeof *r->kid);
    if (r->n_gone || (s->limit && r->n_nodes > s->limit)) refuse("an inconsistent exposure");
    if (!io->out) {
        free(s->by);
        s->room = r->n_nodes;
        s->by = s->room ? nought(s->room,sizeof *s->by) : NULL;
    }
    for (size_t k = 0; k < r->n_nodes; k++) {
        Distinction *d = s->by+k;
        io_size(io,&d->clock.tick), io_size(io,&d->clock.places), io_size(io,&d->clock.lower);
        io_size(io,&d->renewal.tick), io_size(io,&d->renewal.places), io_size(io,&d->renewal.lower);
        io_size(io,&d->hits), io_size(io,&d->n), io_size(io,&d->new_hits), io_size(io,&d->new_n);
        io_bool(io,&d->open);
    }
}

/* Use the most frequently observed width of a completed wait as the
 * local time scale, breaking ties in favour of the incumbent. Even
 * without seeing the previous turn, once past the peak we know that
 * we are late. Only a witnessed origin can justify the finer reading.
 * Early and on-time in a fresh passage are provisional classifications. */
size_t cadence(Cadence *c, size_t elapsed, bool origin, size_t before, size_t cue, size_t world) {
    if (!elapsed) refuse("an approach of no duration");
    size_t width = hold_places(elapsed);
    if (!c->relative) {
        size_t key[] = {width,before,cue};
        return exposure(&c->rate,key,sizeof key / sizeof *key,world,NULL);
    }
    size_t phase = (width >= c->peak) + (size_t)(width > c->peak);
    size_t key[] = {phase,before,cue,width};
    size_t p = exposure(&c->rate,key,sizeof key / sizeof *key - !origin,world,NULL);
    if (world == 1 && origin) {
        c->arrivals = nought_for(c->arrivals,&c->room,width+1,sizeof *c->arrivals);
        if (++c->arrivals[width] > c->arrivals[c->peak]) c->peak = width;
    }
    return p;
}

void cadence_free(Cadence *c) {
    exposure_free(&c->rate);
    free(c->arrivals);
    *c = (Cadence){0};
}

void cadence_io(Io *io, Cadence *c) {
    io_word(io,"entrances");
    io_bool(io,&c->relative);
    io_size(io,&c->peak), io_size(io,&c->room);
    io_fixed(io,&c->arrivals,c->room,sizeof *c->arrivals);
    exposure_io(io,&c->rate);
}

/* A categorical reading has one authority decision for the whole
 * partition. Give every port one part, then divide the remaining
 * budget by the vector of observed counts with one prior on each. */
static void quoted(size_t *out, size_t ports, const size_t *seen, size_t n) {
    size_t unit = (size_t)1 << HOLD_FRACTION;
    Quota q = {unit-ports,hold_sum(n,ports,"a categorical rate"),0};
    for (size_t j = 0; j < ports; j++)
        out[j] = 1 + quota_take(&q,1 + (seen ? seen[j] : 0));
    if (q.phase) refuse("a categorical rate did not close");
}

void partition_init(Partition *r, size_t ports) {
    if (ports <= 1 || ports > (size_t)1 << HOLD_FRACTION) refuse("no positive partition on the exposure grid");
    *r = (Partition){.ports=ports,.scratch=nought(ports+ports,sizeof(size_t))};
}

/* The code of a fixed partition is invariant under reordering the
 * receipts, even with finite-place logarithms. At each nonterminal
 * node one bit chooses a direct table or the sum over child codes.
 * A profitable interaction can thus pay for a neutral first field. */
static void reprice(Partition *r, size_t k) {
    Exposure *s = &r->policy;
    for (;;) {
        const Spelling *v = &s->address.node[k];
        AddressPrice *p = r->price+k;
        size_t old = p->best;
        bool split = v->kid_len && p->children < p->direct;
        if (p->open != split) {
            if (split) s->opened++;
            else s->closed++;
            p->open = split;
        }
        size_t cut = v->kid_len ? (size_t)1 << HOLD_FRACTION : 0;
        p->best = hold_sum(split ? p->children : p->direct,cut,"a partition code");
        if (v->parent == NONE) break;
        k = v->parent;
        size_t *prior = &r->price[k].children;
        if (*prior < old) refuse("an unrecorded continuation");
        *prior = hold_sum(*prior-old,p->best,"the children's code");
    }
}

static void partition_room(Partition *r, size_t k) {
    Exposure *s = &r->policy;
    if (k < s->room) return;
    if (r->portable) r->price = nought_for(r->price,&s->room,k+1,sizeof *r->price);
    else s->by = nought_for(s->by,&s->room,k+1,sizeof *s->by);
    size_t stride = r->portable ? r->ports : r->ports+r->ports;
    size_t need = hold_product(s->room,stride,"a partition's counts");
    r->counts = nought_for(r->counts,&r->room,need,sizeof *r->counts);
}

static size_t fixed_partition(Partition *r, const size_t *key, size_t n, size_t world, size_t *out) {
    Exposure *s = &r->policy;
    if (!s->room) r->fields = n;
    if (n != r->fields) refuse("a different partition depth");
    bool along = true;
    size_t k = 0, d = 0;
    for (size_t i = 0; ; i++) {
        partition_room(r,k);
        AddressPrice *a = r->price+k;
        size_t *history = r->counts+k*r->ports;
        if (along && a->n) quoted(out,r->ports,history,a->n), d = i;
        along &= a->open;
        if (world != NONE) {
            size_t add = hold_lg(hold_sum(a->n,r->ports,"a partition"))-hold_lg(history[world]+1);
            a->direct = hold_sum(a->direct,add,"a direct code");
            history[world]++, a->n++;
        }
        if (i == n || (world == NONE && !along)) break;
        k = world == NONE ? runs_find(&s->address,k,key[i]) : runs_child(&s->address,k,key[i],0);
        if (k == NONE) break;
    }
    if (world != NONE) reprice(r,k);
    return d;
}

size_t partition_read(Partition *r, const size_t *key, size_t n, size_t world, size_t *out) {
    size_t m = r->ports;
    if (!m || (world != NONE && world >= m)) refuse("a return outside the partition");
    Exposure *s = &r->policy;
    bool learn = world != NONE;
    if (learn && !s->address.n_nodes) runs_init(&s->address,0);
    quoted(out,m,NULL,0);
    if (!s->address.n_nodes) return 0;
    if (r->portable) return fixed_partition(r,key,n,world,out);
    size_t k = 0, d = 0, *local = r->scratch, *recent = local+m;
    for (size_t i = 0; ; i++) {
        partition_room(r,k);
        Distinction *a = s->by+k;
        size_t *history = r->counts+k*(m+m), *attempt = history+m;
        bool keep = !i || a->open, fresh = !a->clock.tick;
        quoted(local,m,history,a->n);
        if (learn) {
            quoted(recent,m,attempt,a->new_n);
            bool replace = compare_rates(s,a,i != 0,out[world],local[world],recent[world]);
            history[world]++, attempt[world]++;
            if (replace) memcpy(history,attempt,m*sizeof *history);
            if (!a->renewal.lower) memset(attempt,0,m*sizeof *attempt);
        }
        if (keep) memcpy(out,local,m*sizeof *out), d = i;
        if (i == n || (i && fresh)) break;
        k = learn ? runs_child(&s->address,k,key[i],0) : runs_find(&s->address,k,key[i]);
        if (k == NONE) break;
    }
    return d;
}

void partition_free(Partition *r) {
    exposure_free(&r->policy);
    free(r->counts), free(r->scratch), free(r->price);
    *r = (Partition){0};
}
