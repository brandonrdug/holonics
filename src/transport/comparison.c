/* An edge stores one comparison and its opposite. Reading is simultaneous.
 * The most widely preferred label wins, with the unthresholded potential
 * separating equal vote counts. Only an observed endpoint can move an edge. */
#include "transport/comparison.h"
#include <stdlib.h>
#include <string.h>

static size_t mul(size_t n, size_t w) { return hold_product(n, w, "a comparison"); }

void comparisons_init(Comparisons *c, Chart chart, Card *card) {
    if (!chart.levels) refuse("comparisons without a chart");
    size_t width = chart.width - mul(chart.times, chart.channels);
    *c = (Comparisons){.chart=chart, .card=card, .input=nought(width, sizeof(word))};
    ComparisonOps *a = &c->op;
    a->width = width;
    a->lanes = (size_t)1 << (hold_places(width) >> 1);
    if (card) {
        a->input = card_alloc(card, mul(width, sizeof(word)));
        a->weight = card_span(card), a->response = card_span(card), a->partial = card_span(card);
    }
}

static void launch(Comparisons *c, const char *kernel, size_t n) {
    if (n > (word)-1) refuse("too many lanes for a comparison");
    card_run(c->card, kernel, n, (void *[]){&c->op});
}

static size_t admit(Comparisons *c, size_t name) {
    for (size_t i = 0; i < c->n; i++) if (c->label[i] == name) return i;
    size_t n = hold_sum(c->n, 1, "a name"), old = c->op.edges, fresh = mul(n, c->n) >> 1;
    size_t width = c->op.width, step = mul(width, sizeof(Ratio)), bytes = mul(fresh, step);
    c->label = room_for(c->label, &c->cap, n, sizeof *c->label);
    c->label[c->n] = name;
    c->response = resized(c->response, fresh, sizeof *c->response);
    memset(c->response + old, 0, mul(fresh - old, sizeof(Ratio)));
    if (!c->card) {
        c->weight = resized(c->weight, bytes, 1);
        memset(c->weight + old*width, 0, (fresh-old)*step);
    } else if (fresh) {
        ComparisonOps *a = &c->op;
        size_t extra = mul(fresh - old, step);
        Ratio *zero = nought(extra, 1);
        card_hold(c->card, a->weight, bytes);
        card_hold(c->card, a->response, mul(fresh, sizeof(Ratio)));
        card_hold(c->card, a->partial, mul(mul(fresh, a->lanes), sizeof(Ratio)));
        card_put(c->card, a->weight + old*step, zero, extra);
        card_put(c->card, a->response + old*sizeof(Ratio), zero, (fresh-old)*sizeof(Ratio));
        free(zero);
    }
    c->op.edges = fresh;
    c->n = n;
    return n - 1;
}

/* Give all the areas together the same squared norm as the raw reading,
 * up to rounding and silent views. Then project the joint reading once. */
static void frame(Comparisons *c, const size_t *turn) {
    Chart chart = c->chart;
    word *raw = nought(chart.width, sizeof *raw);
    transport_read(chart, turn, raw);
    size_t n = chart.times*chart.channels, width = c->op.width;
    size_t q = COMPARISON_UNIT, norm = transport_root(mul(chart.levels, q*q));
    Ratio *z = nought(width, sizeof *z);
    for (size_t i = 0; i < width; i++) {
        Ratio a = unpacked_way(raw[i < n ? i : n+i]);
        size_t k = i < n ? norm : q;
        z[i] = (Ratio){a.up*k, a.down*k};
    }
    transport_project(c->input, z, width);
    free(raw), free(z);
}

static bool leads(size_t i, size_t j, const Ratio *vote, const Ratio *p) {
    if (j == NONE) return true;
    if (vote[i].up != vote[j].up) return vote[i].up > vote[j].up;
    if (vote[i].down != vote[j].down) return vote[i].down < vote[j].down;
    return p[i].up > p[j].up || p[i].down < p[j].down;
}

static Verdict verdict(Comparisons *c) {
    if (!c->n) return (Verdict){NONE,NONE,NONE,0,0};
    Ratio *v = nought(c->n, sizeof *v), *p = nought(c->n, sizeof *p);
    size_t best = NONE, second = NONE;
    for (size_t i = 0, k = 0; i < c->n; i++) {
        for (size_t j = 0; j < i; j++, k++) {
            Ratio d = c->response[k];
            p[i] = joint(p[i], d);
            p[j] = joint(p[j], reverse_way(d));
            v[i].up += d.up != 0, v[j].down += d.up != 0;
            v[i].down += d.down != 0, v[j].up += d.down != 0;
        }
    }
    for (size_t i = 0; i < c->n; i++) {
        if (leads(i,best,v,p)) second = best, best = i;
        else if (leads(i,second,v,p)) second = i;
    }
    Verdict z = {c->label[best], second == NONE ? NONE : c->label[second],
                 c->label[transport_best(p,c->n,NONE)], v[best].up, v[best].down};
    free(v), free(p);
    return z;
}

Verdict comparisons_read(Comparisons *c, const size_t *turn) {
    frame(c, turn);
    size_t n = c->op.edges, d = c->op.width;
    if (c->card) {
        card_put(c->card, c->op.input, c->input, mul(d,sizeof(word)));
        if (n) {
            launch(c, "comparison_parts", mul(n, c->op.lanes));
            launch(c, "comparison_sum", n);
            card_get(c->card, c->response, c->op.response, mul(n, sizeof(Ratio)));
        }
    } else {
        for (size_t e = 0; e < n; e++)
            c->response[e] = edge_response(edge_partial(c->weight + e*d, c->input, 0, d, 1));
    }
    c->ready = true;
    return verdict(c);
}

void comparisons_hear(Comparisons *c, size_t name) {
    if (!c->ready || name == NONE) refuse("a comparison returned without its observation");
    if (c->heard >= SIZE_MAX / (COMPARISON_UNIT * COMPARISON_UNIT)) refuse("a comparison beyond its carrier");
    size_t i = admit(c, name), d = c->op.width;
    if (c->card) {
        c->op.name = i;
        launch(c, "comparison_learn", mul(c->n - 1, d));
    } else for (size_t j = 0; j < c->n; j++) {
        if (j == i) continue;
        size_t e = edge_index(i,j);
        Ratio step = edge_impulse(c->response[e], i > j);
        if (!step.up && !step.down) continue;
        Ratio *w = c->weight + e*d;
        for (size_t k = 0; k < d; k++) w[k] = edge_deposit(w[k], c->input[k], step);
    }
    c->heard++;
    c->ready = false;
}

static void leave(Comparisons *c) {
    card_free(c->card, c->op.input);
    card_unspan(c->card, c->op.weight);
    card_unspan(c->card, c->op.response);
    card_unspan(c->card, c->op.partial);
    c->card = NULL;
}

void comparisons_detach(Comparisons *c) {
    if (!c->card) return;
    size_t n = mul(c->op.edges, c->op.width);
    c->weight = nought(n, sizeof *c->weight);
    if (n) card_get(c->card, c->weight, c->op.weight, mul(n, sizeof *c->weight));
    leave(c);
}

void comparisons_free(Comparisons *c) {
    if (c->card) leave(c);
    free(c->weight), free(c->response), free(c->label), free(c->input);
    *c = (Comparisons){0};
}
