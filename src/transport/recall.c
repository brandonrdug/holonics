/* What part of a context's future depends on when a proposed symbol last occurred?
 * Split the remaining mass at ages 1, 3, 7, ... and compare proposed corrections
 * with the actual coarser split before seeing each answer. The cells keep no text. */
#include "transport/transport.h"
#include <stdlib.h>

#define UNIT (CONTACT_ONE + 1)
typedef struct {
    Ratio error, saving;
    size_t trials, variance;
} Split;

struct LagLaw { Split *split; size_t cap; };

static size_t add(size_t x, size_t y) { return hold_sum(x,y,"a lag sum"); }
static size_t mul(size_t x, size_t y) { return hold_product(x,y,"a lag product"); }

void recall_init(Recall *r, size_t n) {
    if (!n) refuse("an empty alphabet");
    *r = (Recall){.ports=n, .last=nought(n,sizeof(size_t)), .drive=nought(n,sizeof(size_t))};
    r->followers = nought(n,sizeof *r->followers);
    r->counts = nought(n,sizeof *r->counts);
    r->inside = nought(n,sizeof *r->inside);
    simplex_init(&r->medium,NULL);
    for (size_t i = 0; i < n; i++) simplex_ensure_port(&r->medium,i);
}

void recall_free(Recall *r) {
    for (size_t i = 0; i < r->room; i++) free(r->rule[i].split);
    free(r->rule);
    free(r->last);
    free(r->drive);
    free(r->followers);
    free(r->counts);
    free(r->inside);
    simplex_free(&r->medium);
    *r = (Recall){0};
}

/* q = p + a p(1-p), with |a| < 1. The accumulated signed error divided
 * by the accumulated Bernoulli variance gives a first-order correction to
 * the log odds. Squash that correction by a = z/(1+|z|). */
static size_t propose(const Split *s, size_t x, size_t total) {
    size_t error = s->error.up | s->error.down, den = add(add(s->variance, UNIT),error);
    size_t shift = hold_places(den);
    shift = shift > SPAN_PLACES-HOLD_FRACTION ? shift - (SPAN_PLACES-HOLD_FRACTION) : 0;
    size_t a = mul(UNIT,error >> shift)/(den >> shift);
    size_t v = mul(x,total-x)/total, dx = mul(v,a)/UNIT;
    return s->error.up ? x+dx : x-dx;
}

static void reflect_cut(Split *s, size_t x, size_t total, size_t test, size_t prior, bool here) {
    size_t p = mul(x,UNIT)/total;
    s->error = joint(s->error, opposed(here ? UNIT : 0,p));
    s->variance = add(s->variance, mul(p,UNIT-p)/UNIT);
    s->saving = joint(s->saving, here ? hold_ratio_of(test,prior) : hold_ratio_of(total-test,total-prior));
    s->trials = add(s->trials,1);
}

static size_t age(const Recall *r, size_t p) {
    if (!r->last[p]) return SPAN_PLACES;
    size_t gap = r->medium.steps - r->last[p] + 1;
    if (r->recent_only && gap > hold_places(r->medium.steps)) return SPAN_PLACES;
    return hold_places(gap)-1;
}

/* A clock can count at most SPAN_PLACES different powers of two. One
 * additional exit is for a symbol never heard. Repeated Simplex contexts
 * can make a different split after paying the length of their own count. */
static void redistribute(Recall *r, size_t y) {
    Simplex *s = &r->medium;
    size_t by[SPAN_PLACES+1] = {0}, assigned[SPAN_PLACES+1] = {0};
    size_t total = 0;
    if (!r->open) {
        size_t k = simplex_followers_counted(s,r->previous,r->followers,r->counts);
        for (size_t i = 0; i < r->ports; i++) r->inside[i] = false;
        for (size_t i = 0; i < k; i++) if (r->counts[i] > 1) r->inside[r->followers[i]] = true;
    }
    size_t target = y == NONE || (!r->open && !r->inside[y]) ? NONE : age(r,y);
    size_t width = hold_places(s->steps);
    for (size_t p = 0; p < r->ports; p++) if (r->open || r->inside[p]) {
        by[age(r,p)] += s->flow[p];
        total += s->flow[p];
    }
    if (!total) return;
    if (y != NONE) r->rule = nought_for(r->rule,&r->room,s->n_v,sizeof *r->rule);
    size_t left = total;
    for (size_t i = 0; i < width && total; i++) {
        size_t x = by[i], choice = x, used = NONE;
        if (!x) continue;
        if (x == total) { assigned[i] = left; left = 0; break; }
        for (size_t j = 0; j <= s->act_len; j++) {
            size_t v = j ? s->act_list[j-1] : s->ground;
            if (j && r->global) break;
            if (v >= r->room) continue;
            if (j && field_of(&s->vx,v,V_N) < width && simplex_kind(s,v) != V_PORT) continue;
            LagLaw *law = r->rule+v;
            if (i >= law->cap) {
                if (target == NONE || target < i) continue;
                size_t old = law->cap;
                law->split = nought_for(law->split,&law->cap,i+1,sizeof *law->split);
                r->cells = add(r->cells,law->cap-old);
                if (!old) r->rules++;
            }
            Split *a = law->split+i;
            size_t next = propose(a,x,total);
            bool keep = a->saving.up > hold_places(a->trials)*UNIT;
            if (target != NONE && target >= i) reflect_cut(a,x,total,next,choice,target == i);
            if (keep) choice = next, used = v;
        }
        if (used != NONE && x != choice) {
            size_t depth = field_of(&s->vx,used,V_DEPTH);
            if (depth > r->deepest) r->deepest = depth;
            if (i+1 > r->farthest) r->farthest = i+1;
            r->moved++;
        }
        assigned[i] = mul(left,choice)/total;
        left -= assigned[i];
        total -= x;
    }
    assigned[SPAN_PLACES] = left;
    /* Hand each bucket to its ports proportionally. The final nonempty
     * port gets the remainder, including when it owns the entire wave. */
    size_t check = 0;
    for (size_t p = 0; p < r->ports; p++) if (s->flow[p]) {
        if (!r->open && !r->inside[p]) { check += s->flow[p]; continue; }
        size_t i = age(r,p), mass = s->flow[p];
        size_t out = mass == by[i] ? assigned[i] : mul(mass,assigned[i])/by[i];
        by[i] -= mass;
        assigned[i] -= out;
        s->flow[p] = out;
        check = add(check,out);
    }
    if (check != s->wave) refuse("the age redistribution changed total mass");
}

size_t recall_step(Recall *r, size_t y) {
    Simplex *s = &r->medium;
    if (y != NONE && y >= r->ports) refuse("a symbol outside the age receiver");
    if (y != NONE) simplex_restore(s);
    simplex_flow(s);
    if (y != NONE) r->baseline = s->flow[y];
    redistribute(r,y);
    size_t said = 0;
    if (y != NONE) {
        for (size_t i = 1; i < r->ports; i++) if (s->flow[i] > s->flow[said]) said = i;
        r->price = s->flow[y];
        simplex_take(s,s->flow,y);
        simplex_learn(s,y);
    } else {
        simplex_drives(s,r->drive);
        said = simplex_pick(s,r->drive);
        simplex_spend(s,said);
        simplex_follow(s,said);
    }
    r->previous = y == NONE ? said : y;
    r->last[r->previous] = s->steps;
    return said;
}
