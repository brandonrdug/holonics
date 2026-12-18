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

Verdict comparisons_among(const Comparisons *c, const size_t *support, size_t stride) {
    if (!c->n) return (Verdict){NONE,NONE,NONE,0,0};
    if (support) {
        size_t present = 0;
        for (size_t i = 0; i < c->n; i++) present += support[i*stride] != 0;
        if (present < 1+1) support = NULL;
    }
    Ratio *v = nought(c->n, sizeof *v), *p = nought(c->n, sizeof *p);
    size_t best = NONE, second = NONE, potential = NONE;
    for (size_t i = 0, k = 0; i < c->n; i++) {
        for (size_t j = 0; j < i; j++, k++) {
            if (support && (!support[i*stride] || !support[j*stride])) continue;
            Ratio d = c->response[k];
            p[i] = joint(p[i], d);
            p[j] = joint(p[j], reverse_way(d));
            v[i].up += d.up != 0, v[j].down += d.up != 0;
            v[i].down += d.down != 0, v[j].up += d.down != 0;
        }
    }
    for (size_t i = 0; i < c->n; i++) {
        if (support && !support[i*stride]) continue;
        if (potential == NONE || p[i].up > p[potential].up || p[i].down < p[potential].down) potential = i;
        if (leads(i,best,v,p)) second = best, best = i;
        else if (leads(i,second,v,p)) second = i;
    }
    Verdict z = {c->label[best], second == NONE ? NONE : c->label[second],
                 c->label[potential], v[best].up, v[best].down};
    free(v), free(p);
    return z;
}

Verdict comparisons_frame(Comparisons *c, const word *input) {
    if (c->input != input) memcpy(c->input,input,c->op.width*sizeof *input);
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
    return comparisons_among(c,NULL,0);
}

Verdict comparisons_read(Comparisons *c, const size_t *turn) {
    frame(c,turn);
    return comparisons_frame(c,c->input);
}

void comparisons_hear(Comparisons *c, size_t name) {
    if (!c->ready || name == NONE) refuse("a comparison returned without its observation");
    if (c->heard >= SIZE_MAX / (COMPARISON_UNIT * COMPARISON_UNIT)) refuse("a comparison beyond its carrier");
    size_t i = admit(c, name), d = c->op.width;
    /* A clock on motion, not elapsed turns. Charge the largest incident
     * correction, the simultaneous amount in the infinity norm. */
    size_t peak = 0;
    for (size_t j = 0; j < c->n; j++) if (j != i) {
        Ratio step = edge_impulse(c->response[edge_index(i,j)],i>j);
        if ((step.up | step.down) > peak) peak = step.up | step.down;
    }
    c->work = hold_sum(c->work,peak,"comparison motion");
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

/* Each new reading can answer a small number of intrinsic binary
 * questions. These are proposed sections, not a list of data sources.
 * Taking a complement reverses polarity while preserving all three
 * tests below (away from a tie). */
struct Leaf {
    size_t key;
    Comparisons fit;
    Evidence merge;
    size_t contact;
    Ratio *sum;
    word *direction;
};

static size_t section(Chart c, const size_t *turn, enum Grain grain) {
    size_t n = c.times * c.channels;
    size_t *row = nought(c.times,sizeof *row), *col = nought(c.channels,sizeof *col);
    size_t total = 0, smallest = turn[0], largest = turn[0], changes = 0;
    unsigned __int128 energy = 0, along = 0, across = 0;
    for (size_t i = 0; i < n; i++) {
        size_t v = turn[i];
        if (v > largest) largest = v;
        if (v < smallest) smallest = v;
        total = hold_sum(total,v,"a turn's mass");
        row[i/c.channels] += v, col[i%c.channels] += v;
        energy += mul(v,v);
        if (i%c.channels) {
            Ratio dx = opposed(v,turn[i-1]);
            across += crossed(dx,dx).up;
            changes += v != turn[i-1];
        }
        if (i >= c.channels) {
            Ratio dt = opposed(v,turn[i-c.channels]);
            along += crossed(dt,dt).up;
        }
    }
    /* Every scaled energy below fits two spans when N times the
     * largest intensity fits one, including the two edge sums. */
    (void)mul(n,largest);
    /* With N = TD remove the constant first. The sum of the row
     * and column projection energies is orthogonal to the remaining
     * rectangle contrast. Compare them in a common unit. */
    unsigned __int128 baseline = (unsigned __int128)total*total;
    unsigned __int128 rows = 0, cols = 0;
    for (size_t i = 0; i < c.times; i++) rows += (unsigned __int128)row[i]*row[i];
    for (size_t i = 0; i < c.channels; i++) cols += (unsigned __int128)col[i]*col[i];
    free(row), free(col);
    unsigned __int128 variance = n*energy - baseline;
    unsigned __int128 additive = (c.times*rows-baseline) + (c.channels*cols-baseline);
    size_t a = additive > variance-additive;
    size_t b = changes > n-c.times-changes;
    size_t d = along*(n-c.times) < across*(n-c.channels);
    size_t positive = total - n*smallest > (unsigned __int128)n*largest - total;
    size_t cut = grain == INTERACTION ? a : grain == CHANGES ? b : grain == DIRECTION ? d : (a+b+d)>>1;
    return (positive<<1) + cut;
}

void sheets_init(Sheets *s, Chart c, Card *card, enum Grain grain, bool nearest) {
    *s = (Sheets){.grain=grain, .nearest=nearest};
    comparisons_init(&s->common,c,card);
}

static size_t find_leaf(Sheets *s, size_t key) {
    for (size_t j = 0; j < s->n; j++) if (s->leaf[j].key == key) return j;
    return NONE;
}

static size_t found(Sheets *s, size_t key) {
    size_t n = s->common.chart.times*s->common.chart.channels;
    s->leaf = room_for(s->leaf,&s->cap,s->n+1,sizeof *s->leaf);
    Leaf *u = s->leaf+s->n;
    *u = (Leaf){.key=key,.sum=nought(n,sizeof(Ratio)),.direction=nought(n,sizeof(word))};
    comparisons_init(&u->fit,s->common.chart,s->common.card);
    return s->n++;
}

/* A comparison was paid for at a particular state of the common
 * graph. Its endpoints can have moved while this receiver was absent.
 * Give each excess win one unit of motion credit. The graph cannot
 * keep lending against more change without another comparison. */
static bool use_common(const Sheets *s, const Leaf *u) {
    Evidence e = u->merge;
    if (s->local_only || !preserve(e)) return false;
    if (s->stationary) return true;
    size_t spare = e.wins-e.losses-hold_places(e.wins+e.losses);
    return (s->common.work-u->contact) / COMPARISON_UNIT < spare;
}

Verdict sheets_read(Sheets *s, const size_t *turn) {
    Comparisons *m = &s->common;
    s->raw = section(m->chart,turn,s->grain);
    s->shared = comparisons_read(m,turn);
    s->selected = find_leaf(s,s->raw);
    s->local = (Verdict){NONE,NONE,NONE,0,0};
    if (s->selected == NONE) return s->shared;
    Leaf *u = s->leaf+s->selected;
    s->local = comparisons_frame(&u->fit,m->input);
    if (s->nearest && s->n > 1) {
        size_t n = m->chart.times*m->chart.channels;
        size_t best = s->selected;
        Ratio high = transport_dot_at(u->direction,m->input,n,1);
        for (size_t i = 0; i < s->n; i++) {
            Ratio a = transport_dot_at(s->leaf[i].direction,m->input,n,1);
            if (a.up > high.up) high = a, best = i;
        }
        if (best != s->selected) {
            Leaf *near = s->leaf+best;
            Verdict z = comparisons_frame(&near->fit,m->input);
            return use_common(s,near) ? s->shared : z;
        }
    }
    return use_common(s,u) ? s->shared : s->local;
}

void sheets_hear(Sheets *s, size_t y) {
    Comparisons *m = &s->common;
    if (!m->ready) refuse("a second answer on the same turn");
    size_t n = m->chart.times*m->chart.channels;
    if (s->selected == NONE) {
        s->selected = found(s,s->raw);
        (void)comparisons_frame(&s->leaf[s->selected].fit,m->input);
    }
    Leaf *u = s->leaf+s->selected;
    if (!s->stationary && preserve(u->merge) && !use_common(s,u)) u->merge = (Evidence){0};
    if (s->local.winner != NONE)
        witness(&u->merge,s->shared.winner == y,s->local.winner == y);
    for (size_t i = 0; i < n; i++) u->sum[i] = joint(u->sum[i],unpacked_way(m->input[i]));
    transport_project(u->direction,u->sum,n);
    comparisons_hear(&u->fit,y);
    comparisons_hear(m,y);
    u->contact = m->work;
}

void sheets_detach(Sheets *s) {
    comparisons_detach(&s->common);
    for (size_t j = 0; j < s->n; j++) comparisons_detach(&s->leaf[j].fit);
}

void sheets_free(Sheets *s) {
    comparisons_free(&s->common);
    for (size_t j = 0; j < s->n; j++) {
        comparisons_free(&s->leaf[j].fit);
        free(s->leaf[j].sum), free(s->leaf[j].direction);
    }
    free(s->leaf);
    *s = (Sheets){0};
}
