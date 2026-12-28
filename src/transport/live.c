/* The row of the area at occurrence i, with the first leg pointed there:
 *      A_i(b) = #(b after i) - #(b before i).
 * Another copy sees just the two neighbouring contacts. A score is a contraction with
 * these two rows, shared across occurrences. Only its other leg has a lasting name.
 * The control adds the two directions. No position, type, answer slot or verb is given. */
#include "transport/transport.h"
#include <stdlib.h>

typedef struct { Ratio all, near; } Arms;
struct Receptor {
    Arms *w;
    size_t cap;
    Ratio base;
    size_t group, next, count, mate;
};

static bool greater(Ratio a, Ratio b) { return a.up > b.up || a.down < b.down; }

/* Read all the pointed rows by two running sums. An unallocated port has no weight,
 * but it has a pointed row. Thus a name never heard can still win. */
static void scores(const Receptor *q, const size_t *x, size_t n, Ratio *s, bool blind) {
    Ratio right = {0}, left = {0};
    for (size_t j = 0; j < n; j++) if (x[j] < q->cap) right = joint(right, q->w[x[j]].all);
    for (size_t i = 0; i < n; i++) {
        Arms v = x[i] < q->cap ? q->w[x[i]] : (Arms){0};
        right = joint(right, reverse_way(v.all));
        Ratio a = left, b = right;
        if (i && x[i-1] < q->cap) a = joint(a, q->w[x[i-1]].near);
        if (i+1 < n && x[i+1] < q->cap) b = joint(b, q->w[x[i+1]].near);
        s[i] = joint(q->base, joint(b, blind ? a : reverse_way(a)));
        left = joint(left, v.all);
    }
}

/* A repeated port offers its strongest occurrence. The extra occurrence at n is silence,
 * the right answer for a symbol outside the passage. Ties between ports abstain at test. */
static size_t best(const size_t *x, const Ratio *s, size_t n, size_t except) {
    size_t b = NONE;
    for (size_t i = 0; i <= n; i++) {
        if (except < n ? i < n && x[i] == x[except] : except == n && i == n) continue;
        if (b == NONE || greater(s[i], s[b])) b = i;
    }
    return b;
}

static void point(Arms *d, const size_t *x, size_t n, size_t i, bool blind, bool back) {
    if (i == n) return;
    for (size_t j = 0; j < n; j++) if (j != i) {
        Ratio v = (back != (j < i && !blind)) ? (Ratio){0,1} : (Ratio){1,0};
        Arms *a = d + x[j];
        a->all = joint(a->all, v);
        if (i+1 == j || j+1 == i) a->near = joint(a->near, v);
    }
}

/* In the primal coordinates the balanced return is along d = phi(world) - phi(rival).
 * Its squared length is the margin gained by one such return. */
static void correct(Live *l, Receptor *q, const size_t *x, size_t n, size_t world, Ratio *s, Arms *d) {

    s[n] = (Ratio){0};
    size_t a = n;
    for (size_t i = 0; i < n; i++) if (x[i] == world && (a == n || greater(s[i], s[a]))) a = i;
    size_t b = best(x, s, n, a);
    Ratio owed = joint((Ratio){CONTACT_ONE, 0}, joint(s[b], reverse_way(s[a])));
    if (!owed.up) return;
    point(d, x, n, a, l->unoriented, false);
    point(d, x, n, b, l->unoriented, true);
    Ratio bias = opposed(a < n ? 1 : 0, b < n ? 1 : 0);
    size_t norm = crossed(bias, bias).up;
    for (size_t i = 0; i < l->n; i++) {
        norm = hold_sum(norm, crossed(d[i].all, d[i].all).up, "a return");
        norm = hold_sum(norm, crossed(d[i].near, d[i].near).up, "a return");
    }
    if (!norm) return;
    Ratio amount = {(owed.up-1)/norm+1, 0};
    q->base = joint(q->base, crossed(bias, amount));
    for (size_t i = 0; i < l->n; i++) {
        if (!d[i].all.up && !d[i].all.down && !d[i].near.up && !d[i].near.down) continue;
        q->w = nought_for(q->w, &q->cap, i+1, sizeof *q->w);
        q->w[i].all = joint(q->w[i].all, crossed(d[i].all, amount));
        q->w[i].near = joint(q->w[i].near, crossed(d[i].near, amount));
        d[i] = (Arms){0};
    }
}

/* A possible return has equal counts across all completed paths. Refine the previous
 * partition by this path's count. A class of exactly two offers a pair, oriented by first
 * arrival. This is a hypothesis about a receiver. Equal counts alone cannot imply nesting. */
static void refine(Live *l) {
    Receptor *p = l->port;
    for (size_t i = 0; i < l->n; i++) {
        size_t j = 0;
        while (j < i && (p[i].group != p[j].group || p[i].count != p[j].count)) j++;
        p[i].next = j;
        p[i].mate = NONE;
    }
    for (size_t i = 0; i < l->n; i++) {
        p[i].group = p[i].next;
        p[i].count = 0;
        if (p[i].group != i) continue;
        size_t mate = NONE;
        for (size_t j = i+1; j < l->n; j++) if (p[j].next == i) {
            if (mate != NONE) { mate = NONE; break; }
            mate = j;
        }
        if (mate != NONE) p[i].mate = mate, p[mate].mate = i;
    }
}

/* Restore the passage before an excursion only at a witnessed return. A crossing, an
 * unmatched return or a new port cannot take an open port off the path. */
static size_t append(const Live *l, size_t *x, size_t n, size_t y, bool reduce) {
    if (reduce && y < l->n && l->port[y].mate < y) {
        for (size_t j = n; j; j--) {
            size_t p = x[j-1];
            if (p < l->n && l->port[p].mate != NONE && p < l->port[p].mate) {
                if (l->port[p].mate == y) return j-1;
                break;
            }
        }
    }
    x[n] = y;
    return n+1;
}

/* Pair membership and the decision to forget an interior are separate questions.
 * Index potential partners only on co-occurrence. Absences count against a pair
 * through the two endpoints' row totals, without a visit to every absent port. */
typedef struct {
    size_t first, last, together, balanced, nested, next;
    Evidence interior;
} Link;

typedef struct {
    size_t exposure, lead, strength, chain;
    bool tie;
} Endpoint;

typedef struct {
    Receptor read;
    Evidence detail;
    size_t visits, fallback;
} Query;

struct Retained {
    Simplex contexts;
    Query *query;
    size_t room, limit;
    Endpoint *end;
    size_t ends;
    Link *link;
    size_t links, cap;
    bool force_cut;
};

void live_preserve(Live *l, size_t limit, bool force_cut) {
    if (l->policy || l->n) refuse("choose the live policy before hearing");
    Retained *p = l->policy = nought(1, sizeof *p);
    p->limit = limit;
    p->force_cut = force_cut;
    simplex_init(&p->contexts, NULL);
}

static Link *link_for(Retained *p, size_t a, size_t b) {
    for (size_t ref = p->end[a].chain; ref; ref = p->link[ref-1].next)
        if (p->link[ref-1].last == b) return p->link + (ref-1);
    p->link = room_for(p->link, &p->cap, p->links+1, sizeof *p->link);
    Link *e = p->link + p->links++;
    *e = (Link){.first = a, .last = b, .next = p->end[a].chain};
    p->end[a].chain = p->links;
    return e;
}

static void offer(Endpoint *a, size_t link, size_t strength) {
    if (strength > a->strength) a->strength = strength, a->lead = link, a->tie = false;
    else if (strength == a->strength) a->tie = true;
}

static void balance(Live *l, const size_t *row, size_t n) {
    Retained *p = l->policy;
    p->end = nought_for(p->end, &p->ends, l->n, sizeof *p->end);
    size_t *ports = nought(n, sizeof *ports), m = 0;
    for (size_t k = 0; k < n; k++) {
        size_t a = row[k];
        if (!l->port[a].count++) {
            ports[m++] = a;
            p->end[a].exposure = hold_sum(p->end[a].exposure, 1, "exposures");
        }
    }
    /* First occurrence in this row determines the direction tried. A reversal
     * counts against the original direction even when multiplicities agree. */
    for (size_t i = 0; i < m; i++) for (size_t j = i+1; j < m; j++) {
        size_t a = ports[i], b = ports[j];
        Link *e = link_for(p, a, b);
        e->together++;
        if (l->port[a].count != l->port[b].count) continue;
        size_t depth = 0;
        bool sound = true, nested = false;
        for (size_t k = 0; k < n; k++) {
            if (row[k] == a && ++depth > 1) nested = true;
            if (row[k] == b) {
                if (!depth) { sound = false; break; }
                depth--;
            }
        }
        if (sound) e->balanced++, e->nested += nested;
    }
    free(ports);
    for (size_t i = 0; i < l->n; i++) {
        l->port[i].mate = NONE;
        l->port[i].count = 0;
        p->end[i].strength = 0;
    }
    for (size_t j = 0; j < p->links; j++) {
        Link *e = p->link+j;
        Endpoint *a = p->end+e->first, *b = p->end+e->last;
        size_t total = hold_sum(a->exposure, b->exposure-e->together, "pair trials");
        Evidence support = {.wins=e->balanced, .losses=total-e->balanced};
        /* Adjacent separators can agree throughout a corpus. Ask for
         * independent evidence of a departure inside a departure too. */
        if (!preserve(support) || !preserve((Evidence){.wins=e->nested, .losses=support.losses})) continue;
        size_t strength = support.wins-support.losses;
        offer(a, j, strength);
        offer(b, j, strength);
    }
    for (size_t j = 0; j < p->links; j++) {
        Link *e = p->link+j;
        Endpoint a = p->end[e->first], b = p->end[e->last];
        if (a.strength && b.strength && !a.tie && !b.tie && a.lead == j && b.lead == j) {
            l->port[e->first].mate = e->last;
            l->port[e->last].mate = e->first;
        }
    }
}

/* A previously unheard trailing symbol has no trained query. Hold the last
 * available query across it. Never create a context during a question. */
static size_t cue(const Live *l, const size_t *x, size_t n) {
    while (n && x[n-1] >= l->n) n--;
    return n;
}

static size_t forecast(const Receptor *q, const size_t *x, size_t n, Ratio *s, bool blind) {
    scores(q, x, n, s, blind);
    s[n] = (Ratio){0};
    size_t a = best(x, s, n, NONE), b = best(x, s, n, a);
    return a < n && greater(s[a], s[b]) ? x[a] : NONE;
}

/* The suffix chain is the medium's own. Each repeated vertex competes against
 * the prediction actually available without it, never a hindsight best choice. */
static size_t consult(const Live *l, const size_t *x, size_t n, Ratio *s, LiveTrace *trace) {
    Retained *p = l->policy;
    n = cue(l, x, n);
    if (!n) return NONE;
    const Receptor *q = &l->port[x[n-1]];
    size_t used = 1;
    if (trace) trace->depth = 1;
    for (size_t d = 1; ++d <= n && (!p->limit || d <= p->limit); ) {
        size_t v = simplex_context(&p->contexts, x+n-d, d);
        if (v == NONE || v >= p->room) break;
        const Query *f = p->query + v;
        if (f->fallback == used && preserve(f->detail)) {
            used = d;
            q = &f->read;
            if (trace) trace->depth = d, trace->wins = f->detail.wins, trace->losses = f->detail.losses;
        }
    }
    return forecast(q, x, n, s, l->unoriented);
}

static void compare_depths(Live *l, const size_t *x, size_t n, size_t y, Ratio *s, Arms *delta) {
    Retained *p = l->policy;
    Receptor *q = l->port+x[n-1];
    size_t target = NONE;
    for (size_t i = 0; i < n; i++) if (x[i] == y) target = y;
    size_t used = 1, fallback = forecast(q, x, n, s, l->unoriented);
    correct(l, q, x, n, y, s, delta);
    for (size_t d = 1; ++d <= n && (!p->limit || d <= p->limit); ) {
        size_t v = simplex_context(&p->contexts, x+n-d, d);
        if (v == NONE) break;
        p->query = nought_for(p->query, &p->room, v+1, sizeof *p->query);
        Query *f = p->query + v;
        if (++f->visits < d) continue;
        size_t detail = forecast(&f->read, x, n, s, l->unoriented);
        /* If the fallback changed, credit earned against it cannot be
         * claimed against the new one. The trained covector is still useful. */
        if (f->fallback != used) f->detail = (Evidence){0}, f->fallback = used;
        bool use = preserve(f->detail);
        witness(&f->detail, detail == target, fallback == target);
        if (use) fallback = detail, used = d;
        correct(l, &f->read, x, n, y, s, delta);
    }
}

/* Structural matching always closes the frame. Whether its contents remain
 * visible outside is learned by trying both futures against the same weights. */
typedef struct { size_t edge, start, prediction; } Frame;

static Frame advance(const Live *l, size_t a, size_t *x, size_t *n, Frame *stack, size_t *depth,
                     bool reduce, LiveTrace *trace) {
    const Retained *p = l->policy;
    Frame last = {.edge=NONE};
    size_t start = *n;
    x[(*n)++] = a;
    if (a >= l->n || l->port[a].mate == NONE) return last;
    size_t j = p->end[a].lead;
    const Link *e = p->link+j;
    if (a == e->first) stack[(*depth)++] = (Frame){.edge=j, .start=start};
    else if (reduce && *depth && stack[*depth-1].edge == j) {
        last = stack[--*depth];
        if (!p->force_cut && preserve(e->interior)) {
            if (trace) trace->retained++;
        } else {
            *n = last.start;
            if (trace) trace->cut++;
        }
    }
    return last;
}

static void adaptive_hear(Live *l, const size_t *row, size_t n) {
    Retained *p = l->policy;
    Simplex *medium = &p->contexts;
    simplex_reset_wave(medium);
    Frame *stack = nought(n, sizeof *stack);
    Ratio *s = nought(n+1, sizeof *s);
    Arms *delta = nought(hold_sum(l->n, n, "a live path"), sizeof *delta);
    size_t *x = nought(n, sizeof *x), len = 0, depth = 0;
    Frame last = {.edge=NONE};
    size_t whole = 0;
    for (size_t i = 0; i < n; i++) {
        size_t y = row[i];
        if (y > l->n) refuse("name new ports in order of arrival");
        if (last.edge != NONE && (y == l->n || l->port[y].mate == NONE)) {
            size_t full = consult(l, x, whole, s, NULL);
            witness(&p->link[last.edge].interior, full == y, last.prediction == y);
        }
        last.edge = NONE;
        /* Learn on the complete physical stream even when a quotient is used.
         * Otherwise an early cut could erase all its own counterexamples. */
        /* Save the outside prediction before the opener can teach its
         * context to expect the interruption itself. */
        size_t outside = NONE;
        if (y < l->n && l->port[y].mate != NONE && p->link[p->end[y].lead].first == y)
            outside = consult(l, x, len, s, NULL);
        if (i) compare_depths(l, row, i, y, s, delta);
        simplex_learn(medium, y);
        if (y == l->n) {
            l->port = nought_for(l->port, &l->room, y+1, sizeof *l->port);
            l->port[y].mate = NONE;
            l->n++;
        }
        whole = len+1;
        size_t old = depth;
        last = advance(l, y, x, &len, stack, &depth, true, NULL);
        if (depth > old) stack[old].prediction = outside;
    }
    balance(l, row, n);
    free(x);
    free(delta);
    free(s);
    free(stack);
}

void live_hear(Live *l, const size_t *row, size_t n) {
    if (l->policy) { adaptive_hear(l, row, n); return; }
    size_t *x = nought(n, sizeof *x), len = 0;
    Ratio *s = nought(n, sizeof *s);
    Arms *d = nought(hold_sum(l->n, n, "a live path"), sizeof *d);
    size_t prior = l->n;
    for (size_t i = 0; i < n; i++) {
        size_t y = row[i];
        if (y > l->n) refuse("name new ports in order of arrival");
        if (len) {
            Receptor *q = l->port + x[len-1];
            scores(q, x, len, s, l->unoriented);
            correct(l, q, x, len, y, s, d);
        }
        if (y == l->n) {
            l->port = nought_for(l->port, &l->room, y+1, sizeof *l->port);
            l->port[y].group = prior;
            l->port[y].mate = NONE;
            l->n++;
        }
        l->port[y].count++;
        len = append(l, x, len, y, true);
    }
    refine(l);
    free(d);
    free(s);
    free(x);
}

Reply live_ask(const Live *l, const size_t *row, size_t n, bool reduce) {
    return live_trace(l, row, n, reduce, NULL);
}

Reply live_trace(const Live *l, const size_t *row, size_t n, bool reduce, LiveTrace *trace) {
    Reply r = {NONE, NONE};
    if (trace) *trace = (LiveTrace){0};
    if (l->policy) {
        Frame *stack = nought(n, sizeof *stack);
        size_t *path = nought(n, sizeof *path);
        Ratio *s = nought(n+1, sizeof *s);
        size_t k = 0, depth = 0;
        for (size_t i = 0; i < n; i++) advance(l, row[i], path, &k, stack, &depth, reduce, trace);
        if (depth) r.close = l->policy->link[stack[depth-1].edge].last;
        r.say = consult(l, path, k, s, trace);
        if (trace) {
            const Retained *p = l->policy;
            for (size_t j = 0; j < p->links; j++)
                trace->pairs += l->port[p->link[j].first].mate == p->link[j].last;
            for (size_t j = 0; j < p->room; j++) {
                trace->receivers += p->query[j].visits != 0;
                trace->promoted += preserve(p->query[j].detail);
            }
        }
        free(stack);
        free(path);
        free(s);
        return r;
    }
    size_t *x = nought(n, sizeof *x), len = 0;
    for (size_t i = 0; i < n; i++) len = append(l, x, len, row[i], reduce);
    for (size_t j = len; j && r.close == NONE; j--) {
        size_t p = x[j-1];
        if (p < l->n && l->port[p].mate != NONE && p < l->port[p].mate) r.close = l->port[p].mate;
    }
    if (len && x[len-1] < l->n) {
        Ratio *s = nought(len+1, sizeof *s);
        scores(l->port+x[len-1], x, len, s, l->unoriented);
        size_t a = best(x, s, len, NONE), b = best(x, s, len, a);
        if (a < len && greater(s[a], s[b])) r.say = x[a];
        free(s);
    }
    free(x);
    return r;
}

void live_boundary_face(const Live *l, const size_t *row, size_t n, bool reduce, LiveBoundary *out) {
    if (!out) return;
    *out = (LiveBoundary){.open_depth = 0, .expected_close = NONE, .reply = NONE, .silence_margin = {0, 0},
                          .silence_wins = false, .boundary_closed = true};
    if (!l || !row || !n) return;
    if (l->policy) {
        const Retained *p = l->policy;
        Frame *stack = nought(n, sizeof *stack);
        size_t *path = nought(n, sizeof *path);
        Ratio *s = nought(n + 1, sizeof *s);
        size_t k = 0, depth = 0;
        for (size_t i = 0; i < n; i++) (void)advance(l, row[i], path, &k, stack, &depth, reduce, NULL);
        out->open_depth = depth;
        if (depth) out->expected_close = p->link[stack[depth - 1].edge].last;
        size_t m = cue(l, path, k);
        if (m) {
            const Receptor *q = &l->port[path[m - 1]];
            size_t used = 1;
            for (size_t d = 1; ++d <= m && (!p->limit || d <= p->limit); ) {
                size_t v = simplex_context(&p->contexts, path + m - d, d);
                if (v == NONE || v >= p->room) break;
                const Query *f = p->query + v;
                if (f->fallback == used && preserve(f->detail)) used = d, q = &f->read;
            }
            scores(q, path, m, s, l->unoriented);
            s[m] = (Ratio){0, 0};
            size_t a = best(path, s, m, NONE), b = best(path, s, m, a);
            if (a < m && greater(s[a], s[b])) out->reply = path[a];
            else if (a == m && b < m && greater(s[m], s[b]))
                out->silence_wins = true, out->silence_margin = reverse_way(s[b]);
        }
        out->boundary_closed = !out->open_depth && out->reply == NONE;
        free(stack), free(path), free(s);
        return;
    }
    size_t *x = nought(n, sizeof *x), len = 0;
    for (size_t i = 0; i < n; i++) len = append(l, x, len, row[i], reduce);
    for (size_t j = len; j; j--) {
        size_t p = x[j - 1];
        if (p < l->n && l->port[p].mate != NONE && p < l->port[p].mate) {
            if (out->expected_close == NONE) out->expected_close = l->port[p].mate;
            out->open_depth++;
        }
    }
    if (len && x[len - 1] < l->n) {
        Ratio *s = nought(len + 1, sizeof *s);
        scores(l->port + x[len - 1], x, len, s, l->unoriented);
        s[len] = (Ratio){0, 0};
        size_t a = best(x, s, len, NONE), b = best(x, s, len, a);
        if (a < len && greater(s[a], s[b])) out->reply = x[a];
        else if (a == len && b < len && greater(s[len], s[b]))
            out->silence_wins = true, out->silence_margin = reverse_way(s[b]);
        free(s);
    }
    out->boundary_closed = !out->open_depth && out->reply == NONE;
    free(x);
}

void live_free(Live *l) {
    Retained *p = l->policy;
    if (p) {
        simplex_free(&p->contexts);
        for (size_t i = 0; i < p->room; i++) free(p->query[i].read.w);
        free(p->query);
        free(p->end);
        free(p->link);
        free(p);
    }
    for (size_t i = 0; i < l->n; i++) free(l->port[i].w);
    free(l->port);
    *l = (Live){0};
}

/* A continuous stream needs a share even where no earlier occurrence fits. The current
 * medium supplies it. The receiver bends its odds by a reciprocal pair and gets back
 * (what came - what the bent wave expected) on each of its live occurrences. */
void relay_init(Relay *r) {
    *r = (Relay){0};
    simplex_init(&r->medium, NULL);
}

void relay_free(Relay *r) {
    live_free(&r->live);
    simplex_free(&r->medium);
    free(r->latest);
    free(r->tilt);
    *r = (Relay){0};
}

static void change_weight(Ratio *w, Ratio delta, size_t pace) {
    *w = joint(*w, divided(delta, pace));
}

static void reflect(Relay *r, Receptor *q, size_t symbol) {
    Simplex *s = &r->medium;
    q->count = hold_sum(q->count, 1, "a reception");
    size_t n = r->len, *x = r->history, rate = transport_root(q->count);
    q->w = nought_for(q->w, &q->cap, s->n_ports, sizeof *q->w);
    Ratio sum = {0}, error[SPAN_PLACES] = {0};
    for (size_t i = 0; i < n; i++) if (r->latest[x[i]] == i) {
        error[i] = opposed(s->port_sym[x[i]] == symbol ? s->wave : 0, s->flow[x[i]]);
        error[i] = divided(error[i], s->wave >> HOLD_FRACTION);
        sum = joint(sum, error[i]);
    }
    change_weight(&q->base, sum, rate);
    if (r->recency) return;
    Ratio left = {0}, right = sum;
    for (size_t i = 0; i < n; i++) {
        right = joint(right, reverse_way(error[i]));
        Ratio delta = joint(left, r->live.unoriented ? right : reverse_way(right));
        Arms *w = q->w + x[i];
        change_weight(&w->all, delta, rate*n);
        Ratio near = {0};
        if (i) near = error[i-1];
        if (i+1 < n) near = joint(near, r->live.unoriented ? error[i+1] : reverse_way(error[i+1]));
        change_weight(&w->near, near, rate);
        left = joint(left, error[i]);
    }
}

size_t relay_step(Relay *r, size_t sym) {
    Simplex *s = &r->medium;
    size_t *x = r->history, n = r->len, unit = CONTACT_ONE + 1;
    if (sym != NONE) simplex_restore(s);
    if (n) {
        Live *l = &r->live;
        size_t m = s->n_ports;
        l->port = nought_for(l->port, &l->room, m, sizeof *l->port);
        l->n = m;
        r->latest = room_for(r->latest, &r->room, m, sizeof *r->latest);
        if (s->port_of_len > r->symbols) {
            r->tilt = resized(r->tilt, s->port_of_len, sizeof *r->tilt);
            while (r->symbols < s->port_of_len) r->tilt[r->symbols++] = unit;
        }
        Receptor *q = l->port + x[n-1];
        Ratio score[SPAN_PLACES];
        scores(q, x, n, score, l->unoriented);
        for (size_t i = 0; i < n; i++) {
            r->latest[x[i]] = i;
            Ratio z = score[i];
            size_t u = hold_sum(unit, z.up, "a live tilt"), d = hold_sum(unit, z.down, "a live tilt");
            size_t tilt = hold_product(unit, u, "a live tilt") / d;
            r->tilt[s->port_sym[x[i]]] = tilt ? tilt : 1;
        }
        simplex_tell_whole(s, 0, r->tilt, r->symbols);
        for (size_t i = 0; i < n; i++) r->tilt[s->port_sym[x[i]]] = unit;
        if (sym != NONE) {
            simplex_flow(s);
            reflect(r, q, sym);
        }
    }
    size_t said = simplex_step(s, sym), y = sym == NONE ? said : sym;
    if (y != NONE) {
        if (n && n >= hold_places(s->steps)) {
            for (size_t i = 1; i < n; i++) x[i-1] = x[i];
            n--;
        }
        x[n] = s->port_of[y];
        r->len = n+1;
    }
    return said;
}
