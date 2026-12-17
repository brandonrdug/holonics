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
static void teach(Live *l, const size_t *x, size_t n, size_t world, Ratio *s, Arms *d) {
    Receptor *q = l->port + x[n-1];
    scores(q, x, n, s, l->unoriented);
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

void live_hear(Live *l, const size_t *row, size_t n) {
    size_t *x = nought(n, sizeof *x), len = 0;
    Ratio *s = nought(n, sizeof *s);
    Arms *d = nought(hold_sum(l->n, n, "a live path"), sizeof *d);
    size_t prior = l->n;
    for (size_t i = 0; i < n; i++) {
        size_t y = row[i];
        if (y > l->n) refuse("name new ports in order of arrival");
        if (len) teach(l, x, len, y, s, d);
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
    Reply r = {NONE, NONE};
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

void live_free(Live *l) {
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
