/* age.c: conserved bipolar dyadic-age transport q = p + a p(1-p), a = E / (1 + V + |E|).
 * Implements both Astra's byte-level Recall (5d51332f4) and sparse AgeLaw / UnitAge for
 * Level-1 Holarchy units (O(unique units in passage) per step, delivered via Saying). */
#include "transport/transport.h"
#include <stdlib.h>

#define UNIT (CONTACT_ONE + 1)

typedef struct {
    Ratio error, saving;
    size_t trials, variance;
} Split;

struct LagLaw {
    Split *split;
    size_t cap;
};

static size_t add_u(size_t x, size_t y) { return hold_sum(x, y, "a lag sum"); }
static size_t mul_u(size_t x, size_t y) { return hold_product(x, y, "a lag product"); }

static size_t propose_split(const Split *s, size_t x, size_t total) {
    size_t error = s->error.up | s->error.down, den = add_u(add_u(s->variance, UNIT), error);
    size_t shift = hold_places(den);
    shift = shift > SPAN_PLACES - HOLD_FRACTION ? shift - (SPAN_PLACES - HOLD_FRACTION) : 0;
    size_t a = mul_u(UNIT, error >> shift) / (den >> shift);
    size_t v = mul_u(x, total - x) / total, dx = mul_u(v, a) / UNIT;
    return s->error.up ? x + dx : x - dx;
}

static void reflect_split(Split *s, size_t x, size_t total, size_t test, size_t prior, bool here) {
    size_t p = mul_u(x, UNIT) / total;
    s->error = joint(s->error, opposed(here ? UNIT : 0, p));
    s->variance = add_u(s->variance, mul_u(p, UNIT - p) / UNIT);
    s->saving = joint(s->saving, here ? hold_ratio_of(test, prior) : hold_ratio_of(total - test, total - prior));
    s->trials = add_u(s->trials, 1);
}

/* ---- Standalone byte-level Recall (exact Astra 5d51332f4 law) ---- */

void recall_init(Recall *r, size_t n) {
    if (!n) refuse("an empty alphabet");
    *r = (Recall){.ports = n, .last = nought(n, sizeof(size_t)), .drive = nought(n, sizeof(size_t))};
    r->followers = nought(n, sizeof *r->followers);
    r->counts = nought(n, sizeof *r->counts);
    r->inside = nought(n, sizeof *r->inside);
    simplex_init(&r->medium, NULL);
    for (size_t i = 0; i < n; i++) simplex_ensure_port(&r->medium, i);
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

static size_t recall_age(const Recall *r, size_t p) {
    if (!r->last[p]) return SPAN_PLACES;
    size_t gap = r->medium.steps - r->last[p] + 1;
    if (r->recent_only && gap > hold_places(r->medium.steps)) return SPAN_PLACES;
    return hold_places(gap) - 1;
}

static void recall_redistribute(Recall *r, size_t y) {
    Simplex *s = &r->medium;
    size_t by[SPAN_PLACES + 1] = {0}, assigned[SPAN_PLACES + 1] = {0}, total = 0;
    if (!r->open) {
        size_t k = simplex_followers_counted(s, r->previous, r->followers, r->counts);
        for (size_t i = 0; i < r->ports; i++) r->inside[i] = false;
        for (size_t i = 0; i < k; i++)
            if (r->counts[i] > 1) r->inside[r->followers[i]] = true;
    }
    size_t target = y == NONE || (!r->open && !r->inside[y]) ? NONE : recall_age(r, y);
    size_t width = hold_places(s->steps);
    for (size_t p = 0; p < r->ports; p++)
        if (r->open || r->inside[p]) by[recall_age(r, p)] += s->flow[p], total += s->flow[p];
    if (!total) return;
    if (y != NONE) r->rule = nought_for(r->rule, &r->room, s->n_v, sizeof *r->rule);
    size_t left = total;
    for (size_t i = 0; i < width && total; i++) {
        size_t x = by[i], choice = x, used = NONE;
        if (!x) continue;
        if (x == total) { assigned[i] = left; left = 0; break; }
        for (size_t j = 0; j <= s->act_len; j++) {
            size_t v = j ? s->act_list[j - 1] : s->ground;
            if (j && r->global) break;
            if (v >= r->room) continue;
            if (j && field_of(&s->vx, v, V_N) < width && simplex_kind(s, v) != V_PORT) continue;
            LagLaw *law = r->rule + v;
            if (i >= law->cap) {
                if (target == NONE || target < i) continue;
                size_t old = law->cap;
                law->split = nought_for(law->split, &law->cap, i + 1, sizeof *law->split);
                r->cells = add_u(r->cells, law->cap - old);
                if (!old) r->rules++;
            }
            Split *a = law->split + i;
            size_t next = propose_split(a, x, total);
            bool keep = a->saving.up > hold_places(a->trials) * UNIT;
            if (target != NONE && target >= i) reflect_split(a, x, total, next, choice, target == i);
            if (keep) choice = next, used = v;
        }
        if (used != NONE && x != choice) {
            size_t depth = field_of(&s->vx, used, V_DEPTH);
            if (depth > r->deepest) r->deepest = depth;
            if (i + 1 > r->farthest) r->farthest = i + 1;
            r->moved++;
        }
        assigned[i] = mul_u(left, choice) / total;
        left -= assigned[i];
        total -= x;
    }
    assigned[SPAN_PLACES] = left;
    size_t check = 0;
    for (size_t p = 0; p < r->ports; p++)
        if (s->flow[p]) {
            if (!r->open && !r->inside[p]) { check += s->flow[p]; continue; }
            size_t i = recall_age(r, p), mass = s->flow[p];
            size_t out = mass == by[i] ? assigned[i] : mul_u(mass, assigned[i]) / by[i];
            by[i] -= mass;
            assigned[i] -= out;
            s->flow[p] = out;
            check = add_u(check, out);
        }
    if (check != s->wave) refuse("the age redistribution changed total mass");
}

size_t recall_step(Recall *r, size_t y) {
    Simplex *s = &r->medium;
    if (y != NONE && y >= r->ports) refuse("a symbol outside the age receiver");
    if (y != NONE) simplex_restore(s);
    simplex_flow(s);
    if (y != NONE) r->baseline = s->flow[y];
    recall_redistribute(r, y);
    size_t said = 0;
    if (y != NONE) {
        for (size_t i = 1; i < r->ports; i++)
            if (s->flow[i] > s->flow[said]) said = i;
        r->price = s->flow[y];
        simplex_take(s, s->flow, y);
        simplex_learn(s, y);
    } else {
        simplex_drives(s, r->drive);
        said = simplex_pick(s, r->drive);
        simplex_spend(s, said);
        simplex_follow(s, said);
    }
    r->previous = y == NONE ? said : y;
    r->last[r->previous] = s->steps;
    return said;
}

/* ---- Sparse AgeLaw: O(unique symbols seen in passage) for dynamic alphabets (Level 0 or Level 1) ---- */

void age_law_init(AgeLaw *a, bool global) {
    *a = (AgeLaw){.global = global, .open = true};
}

void age_law_free(AgeLaw *a) {
    for (size_t i = 0; i < a->room; i++) free(a->rule[i].split);
    free(a->rule);
    free(a->last);
    free(a->seen);
    free(a->act);
    free(a->seen_flow);
    *a = (AgeLaw){0};
}

void age_law_reset(AgeLaw *a) {
    for (size_t i = 0; i < a->n_seen; i++) a->last[a->seen[i]] = 0;
    a->n_seen = 0;
    a->step = 0;
    a->prepared = false;
    a->moved_any = false;
}

static size_t age_of_port(const AgeLaw *a, size_t port) {
    if (port >= a->last_cap || !a->last[port]) return SPAN_PLACES;
    size_t gap = a->step - a->last[port] + 1;
    return hold_places(gap) - 1;
}

void age_law_touch(AgeLaw *a, size_t port) {
    if (port == NONE) return;
    if (port >= a->last_cap) a->last = nought_for(a->last, &a->last_cap, port + 1, sizeof *a->last);
    if (!a->last[port]) {
        a->seen = room_for(a->seen, &a->seen_cap, a->n_seen + 1, sizeof *a->seen);
        a->seen[a->n_seen++] = port;
    }
    a->step = add_u(a->step, 1);
    a->last[port] = a->step;
}

bool age_law_prepare(AgeLaw *a, Simplex *m, size_t *scale) {
    size_t assigned[SPAN_PLACES + 1] = {0};
    for (size_t i = 0; i <= SPAN_PLACES; i++) scale[i] = UNIT, a->by[i] = 0;
    a->prepared = false, a->moved_any = false;
    if (!m->n_ports || !a->step || !m->wave || !a->n_seen) return false;
    a->seen_flow = room_for(a->seen_flow, &a->seen_flow_cap, a->n_seen, sizeof *a->seen_flow);
    simplex_flow_subset(m, a->seen, a->n_seen, a->seen_flow);
    size_t seen_mass = 0;
    for (size_t i = 0; i < a->n_seen; i++) {
        size_t p = a->seen[i], f = a->seen_flow[i];
        if (p < m->n_ports) a->by[age_of_port(a, p)] += f, seen_mass += f;
    }
    a->by[SPAN_PLACES] = m->wave > seen_mass ? m->wave - seen_mass : 0;
    a->total = m->wave;
    a->width = hold_places(a->step);
    a->n_v_snap = m->n_v;
    a->act = room_for(a->act, &a->act_cap, m->act_len + 1, sizeof *a->act);
    a->n_act = 0;
    a->act[a->n_act++] = m->ground;
    if (!a->global) {
        for (size_t j = 0; j < m->act_len; j++) {
            size_t v = m->act_list[j];
            if (field_of(&m->vx, v, V_N) >= a->width || simplex_kind(m, v) == V_PORT) a->act[a->n_act++] = v;
        }
    }
    size_t total = a->total, left = total;
    bool any = false;
    for (size_t i = 0; i < a->width && total; i++) {
        size_t x = a->by[i], choice = x, used = NONE;
        if (!x) continue;
        if (x == total) { assigned[i] = left; left = 0; break; }
        for (size_t j = 0; j < a->n_act; j++) {
            size_t v = a->act[j];
            if (v >= a->room) continue;
            LagLaw *law = a->rule + v;
            if (i >= law->cap) continue;
            Split *s = law->split + i;
            if (s->saving.up > hold_places(s->trials) * UNIT) choice = propose_split(s, x, total), used = v;
        }
        if (used != NONE && x != choice) {
            if (i + 1 > a->farthest) a->farthest = i + 1;
            a->moved++, any = true;
        }
        assigned[i] = mul_u(left, choice) / total;
        left -= assigned[i];
        total -= x;
    }
    assigned[SPAN_PLACES] = left;
    a->prepared = true, a->moved_any = any;
    if (!any) return false;
    for (size_t i = 0; i <= SPAN_PLACES; i++) {
        if (!a->by[i]) { scale[i] = UNIT; continue; }
        size_t shift = hold_places(a->by[i]);
        shift = shift > SPAN_PLACES - HOLD_FRACTION ? shift - (SPAN_PLACES - HOLD_FRACTION) : 0;
        size_t num = assigned[i] >> shift, den = a->by[i] >> shift;
        scale[i] = den ? mul_u(num, UNIT) / den : UNIT;
        if (!scale[i]) scale[i] = 1;
    }
    return true;
}

void age_law_reflect(AgeLaw *a, size_t world_port) {
    if (!a->prepared || world_port == NONE) { a->prepared = false; return; }
    size_t target = age_of_port(a, world_port), total = a->total;
    a->rule = nought_for(a->rule, &a->room, a->n_v_snap, sizeof *a->rule);
    for (size_t i = 0; i < a->width && total; i++) {
        size_t x = a->by[i], choice = x;
        if (!x) continue;
        if (x == total) break;
        for (size_t j = 0; j < a->n_act; j++) {
            size_t v = a->act[j];
            if (v >= a->room) continue;
            LagLaw *law = a->rule + v;
            if (i >= law->cap) {
                if (target < i) continue;
                size_t old = law->cap;
                law->split = nought_for(law->split, &law->cap, i + 1, sizeof *law->split);
                a->cells = add_u(a->cells, law->cap - old);
                if (!old) a->rules++;
            }
            Split *s = law->split + i;
            size_t next = propose_split(s, x, total);
            bool keep = s->saving.up > hold_places(s->trials) * UNIT;
            if (target >= i) reflect_split(s, x, total, next, choice, target == i);
            if (keep) choice = next;
        }
        total -= x;
    }
    a->prepared = false;
}

bool age_law_step(AgeLaw *a, Simplex *m, size_t world, size_t *scale) {
    bool any = age_law_prepare(a, m, scale);
    if (world != NONE) age_law_reflect(a, world);
    return any;
}

void age_law_apply_flow(const AgeLaw *a, Simplex *m, const size_t *scale) {
    size_t total = 0;
    for (size_t p = 0; p < m->n_ports; p++) {
        if (!m->flow[p]) continue;
        size_t s = scale[age_of_port(a, p)];
        size_t f = (size_t)((unsigned __int128)m->flow[p] * s / UNIT);
        if (!f) f = 1;
        m->flow[p] = f, total = add_u(total, f);
    }
    if (!total) return;
    size_t rem = m->wave, last = NONE;
    for (size_t p = 0; p < m->n_ports; p++)
        if (m->flow[p]) {
            size_t out = (size_t)((unsigned __int128)m->flow[p] * m->wave / total);
            m->flow[p] = out, rem = rem > out ? rem - out : 0, last = p;
        }
    if (last != NONE) m->flow[last] += rem;
}

/* ---- UnitAge: Holarchy Level-1 dyadic-age knower delivered to Level-0 letters via Saying ---- */

void unit_age_init(UnitAge *u, Holarchy *h, bool global) {
    *u = (UnitAge){.h = h, .scale = nought(SPAN_PLACES + 1, sizeof(size_t)), .active = true};
    age_law_init(&u->law, global);
}

void unit_age_free(UnitAge *u) {
    age_law_free(&u->law);
    saying_free(&u->saying);
    free(u->scale);
    *u = (UnitAge){0};
}

void unit_age_reset(UnitAge *u) {
    age_law_reset(&u->law);
    saying_clear(&u->saying, UNIT);
    u->dirty = false, u->has_tilt = false;
}

static void unit_age_rebuild(UnitAge *u) {
    u->dirty = false, u->has_tilt = false;
    if (!u->h || u->h->n <= 1 || u->h->many) return;
    Simplex *m = &u->h->lv[1].m;
    if (!m->n_ports || m->laid.card || !u->law.n_seen) {
        saying_clear(&u->saying, UNIT);
        return;
    }
    if (!age_law_prepare(&u->law, m, u->scale)) {
        saying_clear(&u->saying, UNIT);
        return;
    }
    saying_clear(&u->saying, u->scale[SPAN_PLACES]);
    for (size_t i = 0; i < u->law.n_seen; i++) {
        size_t p = u->law.seen[i];
        if (p >= m->n_ports) continue;
        size_t sym = m->port_sym[p];
        size_t s = u->scale[age_of_port(&u->law, p)];
        if (s != u->scale[SPAN_PLACES]) saying_lay(&u->saying, u->h, sym, NONE, s);
    }
    u->has_tilt = true;
}

void unit_age_hear_unit(UnitAge *u, size_t unit, bool learn) {
    if (!u->active || !u->h || u->h->n <= 1 || u->h->many) return;
    Simplex *m = &u->h->lv[1].m;
    size_t port = unit < m->port_of_len ? m->port_of[unit] : NONE;
    if (learn && port != NONE && u->law.prepared) age_law_reflect(&u->law, port);
    if (port != NONE) age_law_touch(&u->law, port);
    u->dirty = true;
}

static void ua_hear(void *self, size_t sym) {
    UnitAge *u = self;
    if (!u->active || !u->h || u->h->many) return;
    Simplex *m = &u->h->lv[0].m;
    if (m->banded && sym - m->band_first < m->banded) unit_age_reset(u);
}

static void ua_rest(void *self) { unit_age_reset(self); }

static bool ua_says(void *self, size_t *tilt, size_t n_sym, size_t *state) {
    UnitAge *u = self;
    if (!u->active || !u->h || u->h->many || !u->law.n_seen) return false;
    if (u->dirty) unit_age_rebuild(u);
    if (!u->has_tilt) return false;
    if (!saying_says(&u->saying, u->h, u->h->lv[0].places[u->h->here].at, tilt, n_sym)) return false;
    *state = 0;
    return true;
}

Knower unit_age_knower(UnitAge *u) {
    return (Knower){u, ua_hear, ua_hear, ua_rest, ua_says, false, false, ua_hear, NULL, NULL, NULL, NULL, NULL, NULL};
}

static void uaa_hear(void *self, size_t unit) { unit_age_hear_unit(self, unit, true); }
static void uaa_follow(void *self, size_t unit) { unit_age_hear_unit(self, unit, false); }
static bool uaa_says(void *self, size_t *tilt, size_t n_sym, size_t *state) {
    return (void)self, (void)tilt, (void)n_sym, (void)state, false;
}

Knower unit_age_above(UnitAge *u) {
    return (Knower){u, uaa_hear, uaa_follow, ua_rest, uaa_says, false, false, uaa_follow, NULL, NULL, NULL, NULL, NULL, NULL};
}

/* ---- ByteAge: Holarchy Level-0 dyadic-age knower ---- */

void byte_age_init(ByteAge *b, Holarchy *h, bool global) {
    *b = (ByteAge){.h = h, .scale = nought(SPAN_PLACES + 1, sizeof(size_t)), .active = true};
    age_law_init(&b->law, global);
}

void byte_age_free(ByteAge *b) {
    age_law_free(&b->law);
    free(b->scale);
    *b = (ByteAge){0};
}

static void ba_step(ByteAge *b, size_t sym, bool learn) {
    if (!b->active || !b->h || b->h->many) return;
    Simplex *m = &b->h->lv[0].m;
    if (m->banded && sym - m->band_first < m->banded) {
        age_law_reset(&b->law);
        b->dirty = false, b->has_tilt = false;
        return;
    }
    size_t p = sym < m->port_of_len ? m->port_of[sym] : NONE;
    if (learn && p != NONE && b->law.prepared) age_law_reflect(&b->law, p);
    if (p != NONE) age_law_touch(&b->law, p);
    b->dirty = true;
}

static void ba_hear(void *self, size_t sym) { ba_step(self, sym, true); }
static void ba_follow(void *self, size_t sym) { ba_step(self, sym, false); }
static void ba_rest(void *self) { ByteAge *b = self; age_law_reset(&b->law), b->dirty = false, b->has_tilt = false; }

static bool ba_says(void *self, size_t *tilt, size_t n_sym, size_t *state) {
    ByteAge *b = self;
    if (!b->active || !b->h || b->h->many || !b->law.n_seen) return false;
    Simplex *m = &b->h->lv[0].m;
    if (!m->n_ports || m->laid.card) return false;
    if (b->dirty) {
        b->has_tilt = age_law_prepare(&b->law, m, b->scale);
        b->dirty = false;
    }
    if (!b->has_tilt) return false;
    size_t unseen = b->scale[SPAN_PLACES];
    for (size_t x = 0; x < n_sym; x++) tilt[x] = unseen;
    for (size_t i = 0; i < b->law.n_seen; i++) {
        size_t p = b->law.seen[i];
        if (p < m->n_ports && m->port_sym[p] < n_sym) tilt[m->port_sym[p]] = b->scale[age_of_port(&b->law, p)];
    }
    *state = 0;
    return true;
}

Knower byte_age_knower(ByteAge *b) {
    return (Knower){b, ba_hear, ba_follow, ba_rest, ba_says, false, false, ba_follow, NULL, NULL, NULL, NULL, NULL, NULL};
}
