/* What part of a context's future depends on when a proposed symbol last occurred?
 * Split the remaining mass at ages 1, 3, 7, ... and compare proposed corrections
 * with the actual coarser split before seeing each answer. The cells keep no text. */
#include "transport/voice.h"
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
    s->flow_valid = false;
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

/* After Neon's UnitAge. Make the cut on the upper wave once per participating
 * unit. The spelling below can take many crossings before the answer comes
 * back. Retain the pre-crossing masses, even when nothing has earned a tilt. */
static size_t unit_bucket(const UnitAge *u, size_t p) {
    return p < u->last_cap && u->last[p] ? hold_places(u->step - u->last[p] + 1) - 1 : SPAN_PLACES;
}

static void unit_cuts(UnitAge *u, size_t target) {
    size_t left = u->total, total = left;
    for (size_t i = 0; i <= SPAN_PLACES; i++) {
        size_t x = u->mass[i];
        if (!x) { u->scale[i] = UNIT; continue; }
        if (x > total) refuse("upper mass beyond the wave");
        size_t paid = left;
        if (x < total) {
            Split *a = u->rule->split + i;
            size_t test = propose(a, x, total);
            bool keep = a->saving.up > hold_places(a->trials) * UNIT;
            if (target != NONE && target >= i) reflect_cut(a, x, total, test, x, target == i);
            paid = mul(left, keep ? test : x) / total;
        }
        if (target == NONE) {
            u->paid[i] = (Quota){paid,x,0};
            size_t factor = mul(paid, UNIT) / x;
            u->scale[i] = factor ? factor : 1;
            if (paid != x) u->active = true, u->moved++;
        }
        left -= paid;
        total -= x;
    }
    if (left || total) refuse("the upper cuts lost part of a wave");
}

static void unit_prepare(UnitAge *u) {
    Simplex *m = &u->h->lv[1].m;
    u->dirty = u->pending = u->active = false;
    if (!u->n || !m->n_ports || m->laid.card) return;
    if (!u->rule) u->rule = nought(1, sizeof *u->rule);
    u->width = hold_places(u->step);
    u->rule->split = nought_for(u->rule->split, &u->rule->cap, u->width, sizeof *u->rule->split);
    u->flow = room_for(u->flow, &u->flow_cap, u->n, sizeof *u->flow);
    simplex_flow_subset(m, u->seen, u->n, u->flow);
    for (size_t i = 0; i <= SPAN_PLACES; i++) u->mass[i] = 0;
    u->total = u->mass[SPAN_PLACES] = m->wave;
    for (size_t i = 0; i < u->n; i++) {
        if (u->flow[i] > u->mass[SPAN_PLACES]) refuse("a repeated upper port");
        u->mass[unit_bucket(u, u->seen[i])] += u->flow[i];
        u->mass[SPAN_PLACES] -= u->flow[i];
    }
    u->pending = true;
    unit_cuts(u, NONE);
    if (!u->active) return;
    size_t rest = u->scale[SPAN_PLACES];
    saying_clear(&u->saying, u->paired ? u->total : rest);
    for (size_t i = 0; i < u->n; i++) {
        size_t p = u->seen[i], scale = u->scale[unit_bucket(u,p)];
        if (u->paired) {
            size_t f = u->flow[i], after = f ? quota_take(u->paid + unit_bucket(u,p),f) : 0;
            saying_pair(&u->saying,u->h,m->port_sym[p],f,after);
        } else if (scale != rest) saying_lay(&u->saying, u->h, m->port_sym[p], NONE, scale);
    }
}

static void unit_rest(void *self);

static void unit_visit(UnitAge *u, size_t sym, bool learn) {
    if (u->epoch != u->h->spelling_epoch) unit_rest(u);
    if (u->h->many) return;
    Simplex *m = &u->h->lv[1].m;
    size_t p = sym < m->port_of_len ? m->port_of[sym] : NONE;
    if (learn && u->pending) unit_cuts(u, unit_bucket(u, p)), u->trials++;
    u->pending = false;
    if (p != NONE) {
        u->last = nought_for(u->last, &u->last_cap, p + 1, sizeof *u->last);
        if (!u->last[p]) {
            u->seen = room_for(u->seen, &u->seen_cap, u->n + 1, sizeof *u->seen);
            u->seen[u->n++] = p;
        }
        u->step = add(u->step, 1);
        u->last[p] = u->step;
    }
    u->dirty = true;
}

static void unit_rest(void *self) {
    UnitAge *u = self;
    u->epoch = u->h->spelling_epoch;
    for (size_t i = 0; i < u->n; i++) u->last[u->seen[i]] = 0;
    u->step = u->n = 0;
    u->pending = u->active = u->dirty = false;
}

static void unit_letter(void *self, size_t sym) {
    UnitAge *u = self;
    Simplex *m = &u->h->lv[0].m;
    if (sym - m->band_first < m->banded) unit_rest(u);
}

static bool unit_says(void *self, size_t *tilt, size_t n_sym, size_t *state) {
    UnitAge *u = self;
    if (u->epoch != u->h->spelling_epoch) unit_rest(u);
    if (!u->n || u->h->many) return false;
    if (u->dirty) unit_prepare(u);
    *state = 0;
    if (!u->active) return false;
    size_t at = u->h->lv[0].places[u->h->here].at;
    if (u->paired) return saying_change(&u->saying,u->h,at,tilt,n_sym);
    return saying_says(&u->saying,u->h,at,tilt,n_sym);
}

static void unit_hear(void *self, size_t sym) { unit_visit(self, sym, true); }
static void unit_follow(void *self, size_t sym) { unit_visit(self, sym, false); }

Knower unit_age_above(UnitAge *u) {
    return (Knower){.self=u, .hear=unit_hear, .follow=unit_follow, .rest=unit_rest, .heed=unit_follow};
}

static bool unit_held(void *self) { return ((UnitAge *)self)->relative; }

Knower unit_age_knower(UnitAge *u) {
    return (Knower){.self=u, .hear=unit_letter, .follow=unit_letter, .rest=unit_rest, .says=unit_says, .heed=unit_letter, .holds=unit_held};
}

void unit_age_free(UnitAge *u) {
    if (u->rule) free(u->rule->split);
    free(u->rule), free(u->seen), free(u->last), free(u->flow);
    saying_free(&u->saying);
    *u = (UnitAge){0};
}

/* Train the dyadic crossing-clock lag law over committed Hold places with read-only L1 stepping. */
void unit_age_train_hold(UnitAge *u) {
    if (!u || !u->h || u->h->n <= 1) return;
    Holarchy *h = u->h;
    Simplex *m1 = &h->lv[1].m;
    const Hold *t = &h->hold;
    if (m1->n_ports <= 1 || m1->laid.card || !t->span) return;
    size_t n_places = t->n_place + 1, max_p = (size_t)1 << (1 + 1 + 1 + 1), stride = n_places > max_p ? n_places / max_p : 1;
    size_t win = t->span < ((size_t)1 << (1 + 1 + 1 + 1 + 1 + 1)) ? t->span : ((size_t)1 << (1 + 1 + 1 + 1 + 1 + 1));
    bool was_many = h->many, was_learns = m1->learns;
    size_t saved_here = m1->here, saved_nw = m1->n_waves, saved_steps = m1->steps, saved_moments = m1->moments;
    size_t keep_nw = saved_nw > saved_here ? saved_nw : saved_here + 1, scratch = keep_nw;
    h->many = false, m1->learns = false, simplex_enter(m1, scratch);
    for (size_t p = 0; p < n_places; p += stride) {
        size_t len = p < t->n_place ? t->place[p].n : t->n_seq;
        const size_t *seq = p < t->n_place ? t->place[p].seq : t->seq;
        if (len <= 1) continue;
        unit_rest(u), simplex_reset_wave(m1);
        for (size_t i = len > win ? len - win : 0; i < len; i++) {
            size_t sym = seq[i];
            if (h->binder && h->binder->space != NONE) {
                const Level *L0 = &h->lv[0];
                if (sym < L0->n_units && L0->unit_node[sym] && !L0->runs.node[L0->unit_node[sym]].parent &&
                    L0->runs.node[L0->unit_node[sym]].sym == h->binder->space) continue;
            }
            if (u->n) unit_prepare(u);
            unit_visit(u, sym, true), simplex_follow(m1, sym);
        }
    }
    unit_rest(u), simplex_reset_wave(m1), simplex_enter(m1, saved_here);
    if (scratch < m1->n_waves) {
        Place *sw = &m1->waves[scratch];
        for (size_t j = 0; j < sw->n_stretch; j++) free(sw->stretch[j].ring), free(sw->stretch[j].node);
        for (size_t j = 0; j < sw->n_lent; j++)
            free(sw->lent[j].port), free(sw->lent[j].mass), free(sw->lent[j].before), free(sw->lent[j].flowed), free(sw->lent[j].then);
        free(sw->stretch), free(sw->lent), free(sw->told);
        free(sw->act), free(sw->act_wave), free(sw->prev);
        *sw = (Place){0}, m1->n_waves = keep_nw;
    }
    m1->steps = saved_steps, m1->moments = saved_moments, m1->learns = was_learns, h->many = was_many;
}

void unit_age_io(Io *io, UnitAge *u) {
    io_word(io, "unitage1");
    size_t cap = u->rule ? u->rule->cap : 0;
    io_size(io, &cap), io_size(io, &u->moved), io_size(io, &u->trials), io_size(io, &u->epoch);
    io_bool(io, &u->relative), io_bool(io, &u->paired);
    if (!io->out) {
        u->epoch = u->h ? u->h->spelling_epoch : 0;
        if (u->rule) free(u->rule->split), free(u->rule), u->rule = NULL;
        if (cap) u->rule = nought(1, sizeof *u->rule), u->rule->cap = cap, u->rule->split = nought(cap, sizeof *u->rule->split);
    }
    for (size_t i = 0; i < cap; i++) {
        Split *s = &u->rule->split[i];
        io_size(io, &s->error.up), io_size(io, &s->error.down), io_size(io, &s->saving.up), io_size(io, &s->saving.down);
        io_size(io, &s->trials), io_size(io, &s->variance);
    }
    size_t n_seen = u->n;
    io_size(io, &u->step), io_size(io, &n_seen), io_bool(io, &u->dirty);
    if (!io->out) {
        for (size_t i = 0; i < u->n; i++) u->last[u->seen[i]] = 0;
        u->n = n_seen, u->pending = u->active = false;
        if (n_seen) u->seen = room_for(u->seen, &u->seen_cap, n_seen, sizeof *u->seen);
    }
    for (size_t i = 0; i < n_seen; i++) {
        size_t port = io->out ? u->seen[i] : 0, at_step = io->out ? (port < u->last_cap ? u->last[port] : 0) : 0;
        io_size(io, &port), io_size(io, &at_step);
        if (!io->out) u->seen[i] = port, u->last = nought_for(u->last, &u->last_cap, port + 1, sizeof *u->last), u->last[port] = at_step;
    }
    if (!io->out && n_seen) u->dirty = true;
}
