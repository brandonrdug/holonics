/* Grant one reader some of the other's share only when it has paid for
 * the distinction. A changed period starts a new comparison chart. */
#include "transport/hearing.h"
#include <stdlib.h>
#include <string.h>

/* The incidence graph of observed grades and exits defines a
 * population. An isolated visit should not combine two otherwise
 * separate populations. Admit a link when its count squared covers
 * the size of its grade, as for recurrent units at the binder.
 * Traverse the small bipartite graph at read time. */
typedef struct {
    size_t *grades, *names;
    Evidence choices, supported, missing;
} PopulationRead;

static void combine(Evidence *to, Evidence from) {
    to->wins = hold_sum(to->wins,from.wins,"competing readers");
    to->losses = hold_sum(to->losses,from.losses,"competing readers");
}

static PopulationRead population_of(const Hearing *h) {
    size_t width = h->kinds+1, n = h->fit.n;
    PopulationRead p = {.grades=nought(width+n+n+width,sizeof(size_t))};
    p.names = p.grades+width;
    /* A name stands at a grade where its count there, squared, reaches its own count over every grade: where it lives, however
     * many turns of other names the grade holds. By the grade's whole count, a name heard no more left every grade another name
     * went on filling: after the first lesson the transcripts' turns, all of one name, took the spoken digits' grades, and the
     * vote fell to the written digits' (44 of 500 spoken named at 1 GiB; by their own counts 359). */
    size_t *own = p.names+n, *degree = own+n;
    for (size_t i = 0; i < n; i++)
        for (size_t j = 0; j < width; j++) own[i] += h->support[i*width+j];
    for (size_t i = 0; i < n; i++)
        for (size_t j = 0; j < width; j++) {
            size_t seen = h->support[i*width+j];
            degree[j] += seen && (unsigned __int128)seen*seen >= own[i];
        }
    /* A grade with no rivals inherits from the nearest grade with
     * a contest, on both sides in a tie. The distances are counts
     * of distinct levels, independent of their values. */
    size_t nearest = NONE;
    for (size_t j = 0; j < width; j++) if (degree[j] > 1) {
        size_t d = j > h->grade ? j-h->grade : h->grade-j;
        if (d < nearest) nearest = d;
    }
    for (size_t j = 0; j < width; j++)
        if (nearest == NONE || (degree[j] > 1 && (j > h->grade ? j-h->grade : h->grade-j) == nearest))
            p.grades[j] = 1;
    bool changed = true;
    while (changed) {
        changed = false;
        for (size_t i = 0; i < n; i++) {
            if (p.names[i]) continue;
            const size_t *row = h->support+i*width;
            for (size_t g = 0; g < width; g++) if (p.grades[g] && row[g] && (unsigned __int128)row[g]*row[g] >= own[i]) {
                p.names[i] = 1;
                for (size_t j = 0; j < width; j++)
                    if (degree[j] > 1 && !p.grades[j] && row[j] && (unsigned __int128)row[j]*row[j] >= own[i])
                        p.grades[j] = 1, changed = true;
                break;
            }
        }
    }
    for (size_t j = 0; j < width; j++) if (p.grades[j]) {
        if (j < h->room) combine(&p.choices,h->by[j]);
        if (j < h->groups) {
            combine(&p.supported,h->audition[j].supported);
            combine(&p.missing,h->audition[j].missing);
        }
    }
    return p;
}

/* A name after a run of many turns need not name the final turn.
 * In a figure with N observations let B have the current kind of
 * beginning (an entrance or a continuation), and A the proposed
 * exit. At least A+B-N of them, if positive, have both. These are
 * the only votes the two marginal tables can certify together.
 * The entrance and exit need not use the same symbol. An exit so
 * witnessed by fewer turns than the places of all the beginnings
 * of its kind is no more than the address of those turns among
 * them, and is not yet possible: one turn begun after a name and
 * left unnamed, among 90,828, let the unnamed exit back in and the
 * spoken digits fell from 384 of 500 to 46 (December 21). */
static void witnessed_exits(const Hearing *h, size_t *names) {
    const Rings *r = h->turns;
    if (!r || !r->o_cap) return;
    size_t *proven = nought(r->o_cap,sizeof *proven), begun = 0;
    for (size_t j = 0; j < r->n_figure; j++) {
        const Figure *f = r->figure+j;
        size_t begins = rings_beginnings(r,f), other = f->held-begins;
        begun = hold_sum(begun,begins,"beginnings");
        for (size_t i = 0; i < f->after.len; i++) {
            size_t k = f->after.sym[i];
            if (f->after.n[i] > other && k < r->o_cap) proven[k] = hold_sum(proven[k],f->after.n[i]-other,"witnessed exits");
        }
    }
    bool *possible = nought(r->o_cap,sizeof *possible);
    for (size_t k = 0; k < r->o_cap; k++) possible[k] = proven[k] > hold_places(begun);
    free(proven);
    size_t choices = 0;
    for (size_t i = 0; i < h->fit.n; i++) {
        size_t k = h->fit.label[i];
        choices += names[i] && k < r->o_cap && possible[k];
    }
    if (choices > 1) for (size_t i = 0; i < h->fit.n; i++) {
        size_t k = h->fit.label[i];
        if (k >= r->o_cap || !possible[k]) names[i] = 0;
    }
    free(possible);
}

static bool read_turn(void *self, const Met *raw, size_t n, size_t period, bool learn) {
    Hearing *h = self;
    Comparisons *c = &h->fit;
    c->ready = false;
    h->uncovered = false;
    h->vote = (TurnVote){NONE, NONE, NONE, 0, 0};
    if (!period || n % period || !((n / period) >> 1 >> 1)) return false;
    if (c->chart.times != n/period || c->chart.channels != period) {
        if (!learn) return false;
        comparisons_free(c);
        free(h->support), h->support = NULL, h->support_cap = 0;
        free(h->origin), h->origin = NULL, h->origin_cap = 0;
        Chart ch = transport_chart(n/period,period);
        size_t ch_w = ch.width > n ? ch.width - n : 0;
        comparisons_init(c, ch, ch_w >= ((size_t)1 << (CHAR_BIT + (1 << 1))) ? h->card : NULL);
        h->pooled = (Evidence){0}, h->tested = h->delay = 0;
        for (size_t i = 0; i < h->groups; i++) h->audition[i] = (Auditions){0};
        for (size_t i = 0; i < h->room; i++) h->by[i] = (Evidence){0};
    }
    h->x = nought_for(h->x, &h->cap, n, sizeof *h->x); /* nought past the turn: written whole */
    memset(h->counts, 0, h->kinds * sizeof *h->counts);
    h->grade = 0;
    for (size_t i = 0; i < n; i++) {
        if (raw[i].kind >= h->kinds) refuse("a turn past its levels");
        h->x[i] = raw[i].kind;
        h->grade += !h->counts[h->x[i]]++;
    }
    h->forecast = comparisons_read(c, h->x);
    /* A late vertex has seen only its own side of every new edge.
     * It must not overturn every earlier decision in a population
     * where it has never been observed. Keep the complete deposits,
     * restrict just the vote, before the observing turn can join. */
    if (c->n && h->rule == VOTE_COVERAGE) {
        PopulationRead p = population_of(h);
        witnessed_exits(h,p.names);
        h->forecast = comparisons_among(c,p.names,1);
        free(p.grades);
    }
    if (!learn) return false;
    if (h->rule == VOTE_LOCAL || h->rule == VOTE_COVERAGE) {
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
        if (h->rule == VOTE_COVERAGE && h->grade < h->groups)
            witness(&h->audition[h->grade].supported,ours,theirs && !h->uncovered);
        h->tested++;
    }
    comparisons_hear(c, sym);
    if (h->rule == VOTE_COVERAGE) {
        size_t stride = h->kinds+1, i = 0;
        while (i < c->n && c->label[i] != sym) i++;
        if (i == c->n) refuse("a comparison without its endpoint");
        h->support = nought_for(h->support,&h->support_cap,hold_product(c->n,stride,"an incidence table"),sizeof *h->support);
        h->support[i*stride+h->grade]++;
        h->origin = nought_for(h->origin,&h->origin_cap,c->n,sizeof *h->origin);
        size_t T = c->chart.times, C = c->chart.channels, mass = 0, ys = 0, xs = 0;
        for (size_t y = 0; y < T; y++) for (size_t x = 0; x < C; x++) {
            size_t v = h->x[y*C+x];
            ys += v*y, xs += v*x, mass += v;
        }
        if (mass) {
            h->origin[i].t = hold_sum(h->origin[i].t,(ys+(mass>>1))/mass,"a population origin");
            h->origin[i].c = hold_sum(h->origin[i].c,(xs+(mass>>1))/mass,"a population origin");
            h->origin[i].n = hold_sum(h->origin[i].n,1,"a population origin");
        }
    }
}

/* A blind reading tests coverage before observing the exit. An
 * unlabelled figure can fit the interior without knowing its name. */
static void coverage(void *self, size_t unsupported) {
    Hearing *h = self;
    if (h->rule != VOTE_COVERAGE) return;
    h->audition = nought_for(h->audition,&h->groups,h->grade+1,sizeof *h->audition);
    bool missing = h->uncovered = unsupported > (COMPARISON_UNIT >> 1);
    witness(&h->audition[h->grade].missing,missing,!missing);
}

/* Disagreement between two readers after a complete turn. The
 * first reader is measured in a grid relative to the centroid.
 * Test the other by aligning the turn's centroid to the proposed
 * label's observed training centroid, then pooling over the
 * uncertainty of the origin at every resolution up to half the
 * measured coarse cell around that aligned frame. Shifts clip to
 * the sensor window and require at least half the turn's mass to
 * remain in frame. */
typedef struct { size_t t, c; } Origin;

static bool place_read(Comparisons *m, const size_t *from, size_t *seen, Origin at, Origin to) {
    size_t T = m->chart.times, C = m->chart.channels, total = 0, kept = 0;
    memset(seen,0,T*C*sizeof *seen);
    for (size_t y = 0; y < T; y++) for (size_t x = 0; x < C; x++) {
        size_t val = from[y*C+x];
        if (!val) continue;
        total = hold_sum(total,val,"a shifted turn");
        if (y+to.t < at.t || x+to.c < at.c) continue;
        size_t u = y+to.t-at.t, v = x+to.c-at.c;
        if (u >= T || v >= C) continue;
        seen[u*C+v] = val;
        kept = hold_sum(kept,val,"a shifted turn");
    }
    if (!total || kept+kept < total) return false;
    (void)comparisons_read(m,seen);
    return true;
}

static Origin label_origin(const Hearing *h, size_t sym) {
    const Comparisons *m = &h->fit;
    Origin middle = {m->chart.times>>1,m->chart.channels>>1};
    if (!h->origin) return middle;
    for (size_t i = 0; i < m->n && i < h->origin_cap; i++) if (m->label[i] == sym && h->origin[i].n) {
        size_t n = h->origin[i].n;
        return (Origin){(h->origin[i].t+(n>>1))/n,(h->origin[i].c+(n>>1))/n};
    }
    return middle;
}

static bool consistent(Hearing *h, PopulationRead *p) {
    Comparisons *m = &h->fit;
    size_t T = m->chart.times, C = m->chart.channels, best = h->forecast.winner;
    size_t mass = 0, ysum = 0, xsum = 0;
    if (!T || !C || !h->turns || !h->turns->centred) return false;
    for (size_t y = 0; y < T; y++) for (size_t x = 0; x < C; x++) {
        size_t v = h->x[y*C+x];
        ysum += v*y, xsum += v*x, mass += v;
    }
    if (!mass) return false;
    Origin centre = {(ysum+(mass>>1))/mass,(xsum+(mass>>1))/mass};
    size_t *tmp = nought(T*C,sizeof *tmp), *aligned = nought(T*C,sizeof *aligned);
    witnessed_exits(h,p->names);
    Origin target = label_origin(h,best);
    bool same = place_read(m,h->x,aligned,centre,target) && comparisons_among(m,p->names,1).winner == best;
    size_t rt = ((size_t)1 << hold_places(T>>1>>1>>1)) >> 1;
    size_t rc = ((size_t)1 << hold_places(C>>1>>1>>1)) >> 1;
    enum { ALONG, ACROSS, AREA, VIEWS };
    size_t E = m->op.edges;
    Ratio *pool = nought(E*VIEWS+1,sizeof *pool);
    Comparisons test = *m;
    bool measured = false;
    for (size_t w = 1; same && w <= (rt>rc ? rt : rc); w <<= 1) {
        Origin radius = {w < rt ? w : rt,w < rc ? w : rc};
        memset(pool,0,E*VIEWS*sizeof *pool);
        for (size_t i = 0; i <= radius.t+radius.t; i++)
            for (size_t j = 0; j <= radius.c+radius.c; j++) {
                if (!place_read(m,aligned,tmp,radius,(Origin){i,j})) continue;
                measured |= i != radius.t || j != radius.c;
                for (size_t e = 0; e < E; e++) {
                    Ratio z = m->response[e];
                    if (i == radius.t) pool[ALONG*E+e] = joint(pool[ALONG*E+e],z);
                    if (j == radius.c) pool[ACROSS*E+e] = joint(pool[ACROSS*E+e],z);
                    pool[AREA*E+e] = joint(pool[AREA*E+e],z);
                }
            }
        for (size_t k = 0; same && k < VIEWS; k++) {
            test.response = pool+k*E;
            same = comparisons_among(&test,p->names,1).winner == best;
        }
    }
    (void)comparisons_read(m,h->x);
    free(pool), free(tmp), free(aligned);
    return same && measured;
}

static bool share(void *self, size_t *mass, size_t n, size_t unsupported) {
    Hearing *h = self;
    if (!h->fit.ready || h->forecast.winner >= n) return false;
    size_t best = NONE;
    for (size_t i = 0; i < n; i++)
        if (mass[i] && (best == NONE || mass[best] < mass[i])) best = i;
    h->vote = (TurnVote){best, h->forecast.winner, h->forecast.potential, 0, unsupported};
    if (unsupported > COMPARISON_UNIT) refuse("a silent share above unity");
    Evidence e = h->grade < h->room ? h->by[h->grade] : (Evidence){0};
    /* A decisive result in either direction settles ownership. Until
     * then divide responsibility by the record on disagreements. */
    bool reserve = h->rule == VOTE_RESERVE || h->rule == VOTE_LOCAL;
    bool population = false;
    if (h->rule == VOTE_COVERAGE) {
        PopulationRead p = population_of(h);
        e = p.choices;
        /* If the blind trials have more unwitnessed exits than
         * decisive disagreements, the disagreements alone cannot
         * cover the risk. Test against supported votes as well. */
        population = preserve(p.supported) &&
            preserve((Evidence){.wins=p.missing.wins,.losses=e.wins+e.losses});
        if (!population && !preserve(e) && best != h->forecast.winner &&
            !preserve((Evidence){.wins=p.supported.losses, .losses=p.supported.wins}) &&
            consistent(h,&p)) population = true;
        free(p.grades);
    }
    bool decide = h->rule == VOTE_FRONTIER || reserve || h->rule == VOTE_COVERAGE;
    bool conceding = decide && preserve((Evidence){.wins=e.losses, .losses=e.wins});
    if (h->rule == VOTE_COVERAGE && !population && !preserve(e)) conceding = reserve = true;
    if (conceding && !reserve && !population) return false;
    size_t total = 0;
    for (size_t i = 0; i < n; i++) total = hold_sum(total,mass[i],"a turn's claims");
    if (!total) return false;
    size_t trials = hold_sum(e.wins,e.losses,"competing names");
    size_t grant = population || (decide && preserve(e)) ? total :
        conceding ? 0 : (size_t)((unsigned __int128)total * (e.wins+1) / (trials+1+1));
    /* Reserve the part that had no witness to an exit even if the
     * figures earned all the supported part on earlier comparisons. */
    if (decide) grant += (size_t)((unsigned __int128)(total-grant)*unsupported / COMPARISON_UNIT);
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
    return (TurnReader){h,read_turn,answer_turn,share,coverage};
}

void hearing_detach(Hearing *h) {
    comparisons_detach(&h->fit);
    h->card = NULL;
}

void hearing_free(Hearing *h) {
    comparisons_free(&h->fit);
    free(h->by), free(h->x), free(h->counts), free(h->audition), free(h->support), free(h->origin);
    *h = (Hearing){0};
}

static void io_evidence(Io *io, Evidence *e) { io_size(io, &e->wins), io_size(io, &e->losses), io_size(io, &e->trials), io_size(io, &e->last); }

void hearing_io(Io *io, Hearing *h) {
    io_word(io, "second reader");
    Comparisons *c = &h->fit;
    size_t rule = h->rule, kinds = h->kinds;
    io_size(io, &rule), io_size(io, &kinds);
    if (rule != h->rule || kinds != h->kinds) refuse("a second reader of another rule or kinds");
    size_t *chart[] = {&c->chart.times, &c->chart.channels, &c->chart.levels, &c->chart.width};
    Chart was = c->chart;
    for (size_t i = 0; i < sizeof chart / sizeof *chart; i++) io_size(io, chart[i]);
    if (!io->out) { /* the comparisons made again on the chart written, on the card it reads with */
        Chart now = c->chart;
        c->chart = was, comparisons_free(c);
        size_t nn = now.times * now.channels, nw = now.width > nn ? now.width - nn : 0;
        if (now.levels) comparisons_init(c, now, nw >= ((size_t)1 << (CHAR_BIT + (1 << 1))) ? h->card : NULL);
    }
    io_size(io, &c->n), io_size(io, &c->heard), io_size(io, &c->work), io_bool(io, &c->ready);
    io_fixed(io, &c->label, c->n, sizeof *c->label);
    if (!io->out) c->cap = c->n + 1;
    size_t edges = c->op.edges, width = c->op.width;
    io_size(io, &edges);
    if (c->chart.levels) io_bytes(io, c->input, width * sizeof *c->input);
    io_fixed(io, &c->response, edges, sizeof *c->response); /* a ratio is two words */
    size_t n = edges * width;
    Ratio *w = io->out ? NULL : nought(n + 1, sizeof *w);
    if (io->out && c->card && n) w = nought(n + 1, sizeof *w), card_get(c->card, w, c->op.weight, n * sizeof *w);
    io_bytes(io, io->out && !c->card ? c->weight : w, n * sizeof *w);
    if (!io->out) {
        c->op.edges = edges;
        if (!c->card) free(c->weight), c->weight = w, w = NULL;
        else if (n) card_hold(c->card, c->op.weight, n * sizeof *w), card_put(c->card, c->op.weight, w, n * sizeof *w),
                    card_hold(c->card, c->op.response, edges * sizeof(Ratio)), card_hold(c->card, c->op.partial, edges * c->op.lanes * sizeof(Ratio));
        if (c->ready && c->card) {
            card_put(c->card, c->op.input, c->input, width*sizeof *c->input);
            if (edges) card_put(c->card, c->op.response, c->response, edges*sizeof *c->response);
        }
    }
    free(w);
    io_size(io, &h->room);
    if (!io->out) free(h->by), h->by = nought(h->room + 1, sizeof *h->by);
    for (size_t i = 0; i < h->room; i++) io_evidence(io, &h->by[i]);
    io_evidence(io, &h->pooled);
    io_size(io, &h->grade), io_size(io, &h->delay), io_size(io, &h->tested);
    io_size(io, &h->cap), io_fixed(io, &h->x, h->cap, sizeof *h->x), io_fixed(io, &h->counts, h->kinds, sizeof *h->counts);
    size_t *verdict[] = {&h->forecast.winner, &h->forecast.next, &h->forecast.potential, &h->forecast.wins, &h->forecast.defeats,
                         &h->vote.figure, &h->vote.pair, &h->vote.potential, &h->vote.granted, &h->vote.unsupported};
    for (size_t i = 0; i < sizeof verdict / sizeof *verdict; i++) io_size(io, verdict[i]);
    io_size(io, &h->groups), io_fixed(io, &h->audition, h->groups, sizeof *h->audition); /* auditions are words alone */
    io_bool(io,&h->uncovered);
    if (h->rule == VOTE_COVERAGE) {
        char tag[] = "comparison centroids";
        if (io->out && c->n && (!h->origin || h->origin_cap < c->n)) memcpy(tag,"comparison incidence",sizeof tag);
        io_bytes(io,tag,sizeof tag);
        bool has_origin = !memcmp(tag,"comparison centroids",sizeof tag);
        if (!has_origin && memcmp(tag,"comparison incidence",sizeof tag))
            refuse("a second reader without its incidence");
        size_t n = hold_product(c->n,h->kinds+1,"an incidence table");
        io_fixed(io,&h->support,n,sizeof *h->support);
        if (!io->out) h->support_cap = n;
        if (has_origin) {
            io_fixed(io,&h->origin,c->n,sizeof *h->origin);
            if (!io->out) h->origin_cap = c->n;
        } else if (!io->out) free(h->origin), h->origin = NULL, h->origin_cap = 0;
    }
}

