/* Changing the ownership of a recently learned update. Decisions already
 * made stay made. Only the distribution of future responses is revised. */
#include "transport/cohort.h"
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 Wide;

typedef struct {
    Ratio *sum;
    word *axis;
    size_t n;
    Wide power;
} Moment;

struct Population {
    Moment moment;
    Comparisons fit;
};

struct Arrival {
    size_t home, label, row, prior, work;
    word *direction, *frame;
    Ratio *impulse;
    bool outer;
};

static Moment empty(size_t n) {
    return (Moment){.sum=nought(n,sizeof(Ratio)), .axis=nought(n,sizeof(word))};
}

static void clear(Moment *m) {
    free(m->axis), free(m->sum);
    *m = (Moment){0};
}

static void observe(Moment *m, const word *x, size_t n) {
    for (size_t k = 0; k < n; k++) {
        Ratio v = unpacked_way(x[k]);
        m->sum[k] = joint(m->sum[k],v);
        m->power += crossed(v,v).up;
    }
    m->n++;
}

static void accumulate(Moment *a, const Moment *b, size_t n) {
    for (size_t k = 0; k < n; k++) a->sum[k] = joint(a->sum[k],b->sum[k]);
    a->power += b->power;
    a->n += b->n;
    transport_project(a->axis,a->sum,n);
}

/* Average contact of two distinct draws within a group, or one from
 * each of two groups. The diagonal would make every small group seem
 * unusually coherent. A common offset keeps both signs representable.
 * With at most a span / U^2 turns, these sums fit two spans by Cauchy. */
static size_t affinity(const Moment *a, const Moment *b, size_t n) {
    Wide plus = 0, minus = a == b ? a->power : 0;
    for (size_t k = 0; k < n; k++) {
        Ratio u = a->sum[k], v = b->sum[k];
        plus += (Wide)u.up*v.up + (Wide)u.down*v.down;
        minus += (Wide)u.up*v.down + (Wide)u.down*v.up;
    }
    Wide count = (Wide)a->n * (b->n - (a == b));
    size_t offset = CONTACT_ONE * CONTACT_ONE;
    return (size_t)((count*offset + plus - minus)/count);
}

static bool distinct(const Moment *a, const Moment *b, size_t n) {
    if (a->n <= 1 || b->n <= 1) return false;
    size_t wa = affinity(a,a,n), wb = affinity(b,b,n), cross = affinity(a,b,n);
    size_t gap = wa + wb > cross + cross ? wa+wb-cross-cross : 0;
    size_t spread = (CONTACT_ONE * CONTACT_ONE << 1 << 1) - wa - wb;
    return gap+gap > spread;
}

static size_t birth(Cohorts *s) {
    s->population = room_for(s->population,&s->room,s->n+1,sizeof *s->population);
    Population *p = s->population+s->n;
    p->moment = empty(s->chart.times*s->chart.channels);
    comparisons_init(&p->fit,s->chart,NULL);
    return s->n++;
}

void cohorts_init(Cohorts *s, Chart chart, bool centre) {
    *s = (Cohorts){.chart=chart,.centre=centre,
        .direction=nought(chart.times*chart.channels,sizeof(word))};
    (void)birth(s);
}

static bool higher(Ratio a, Ratio b) {
    return a.up > b.up || a.down < b.down;
}

Verdict cohorts_read(Cohorts *s, const size_t *turn) {
    size_t n = s->chart.times*s->chart.channels;
    Ratio *v = nought(n,sizeof *v);
    size_t total = 0;
    if (s->centre) for (size_t j = 0; j < n; j++) total = hold_sum(total,turn[j],"a centre");
    for (size_t j = 0; j < n; j++)
        v[j] = opposed(s->centre ? hold_product(turn[j],n,"a centred observation") : turn[j],total);
    transport_project(s->direction,v,n);
    free(v);
    Ratio best = {0};
    for (size_t i = 0; i < s->n; i++) {
        Ratio value = transport_dot_at(s->population[i].moment.axis,s->direction,n,1);
        if (!i || higher(value,best)) best = value, s->selected = i;
    }
    s->ready = true;
    return comparisons_read(&s->population[s->selected].fit,turn);
}

/* A held interval needs one projected frame and only the incident
 * corrections per turn. No copy of a complete graph. */
static void record_step(Arrival *a, const Comparisons *c, size_t y) {
    a->label = y, a->prior = c->n, a->work = c->work;
    a->row = 0;
    while (a->row < c->n && c->label[a->row] != y) a->row++;
    a->impulse = nought(c->n,sizeof *a->impulse);
    for (size_t j = 0; j < c->n; j++) {
        if (j == a->row) continue;
        Ratio before = a->row == c->n ? (Ratio){0} : c->response[edge_index(j,a->row)];
        a->impulse[j] = edge_impulse(before,a->row > j);
    }
}

static void retain(Arrival *a, Comparisons *c, size_t y, const word *direction, size_t n) {
    size_t width = c->op.width;
    a->frame = nought(width,sizeof *a->frame);
    memcpy(a->frame,c->input,width*sizeof *a->frame);
    a->direction = nought(n,sizeof *a->direction);
    memcpy(a->direction,direction,n*sizeof *a->direction);
    record_step(a,c,y);
}

static void withdraw(Comparisons *c, const Arrival *a) {
    if (c->card || !c->heard || a->row >= c->n || c->label[a->row] != a->label)
        refuse("an out-of-order withdrawal");
    size_t d = c->op.width;
    for (size_t j = 0; j < a->prior; j++) {
        if (j == a->row) continue;
        Ratio *w = c->weight + edge_index(j,a->row)*d;
        Ratio step = reverse_way(a->impulse[j]);
        for (size_t k = 0; k < d; k++) w[k] = edge_deposit(w[k],a->frame[k],step);
    }
    c->work = a->work, c->n = a->prior, c->op.edges = edge_count(c->n), c->heard--;
}

/* Compare the interval to its source. If that shift fails, test whether
 * two interleaved directions inside this same interval are distinct.
 * Seed the second direction with the least aligned observation. A tie
 * stays home. A partition not settled after one pass per member pays
 * nothing. No label occurs in either test. */
static bool divide(Arrival **a, size_t count, const Moment *source, Moment *stay,
                   Moment *away, size_t price, size_t n) {
    Ratio low = {0};
    size_t seed = 0;
    for (size_t i = 0; i < count; i++) {
        observe(stay,a[i]->direction,n);
        Ratio z = transport_dot_at(a[i]->direction,source->axis,n,1);
        if (!i || higher(low,z)) low = z, seed = i;
    }
    if (count > price && distinct(source,stay,n)) {
        for (size_t i = 0; i < count; i++) a[i]->outer = true;
        Moment tmp = *stay; *stay = *away; *away = tmp;
        return true;
    }
    if (count <= price+price || !source->n) return false;
    memcpy(stay->axis,source->axis,n*sizeof(word));
    memcpy(away->axis,a[seed]->direction,n*sizeof(word));
    for (size_t pass = 0; pass < count; pass++) {
        bool changed = false;
        memset(stay->sum,0,n*sizeof(Ratio)), memset(away->sum,0,n*sizeof(Ratio));
        stay->n = away->n = 0;
        stay->power = away->power = 0;
        for (size_t i = 0; i < count; i++) {
            const word *x = a[i]->direction;
            bool beyond = higher(transport_dot_at(x,away->axis,n,1),transport_dot_at(x,stay->axis,n,1));
            changed |= beyond != a[i]->outer;
            a[i]->outer = beyond;
            observe(beyond ? away : stay,x,n);
        }
        if (!changed) return stay->n > price && away->n > price && distinct(stay,away,n);
        if (!stay->n || !away->n) return false;
        transport_project(stay->axis,stay->sum,n);
        transport_project(away->axis,away->sum,n);
    }
    return false;
}

static void omit(Moment *m, const word *x, size_t n) {
    if (!m->n) refuse("an empty moment");
    for (size_t k = 0; k < n; k++) {
        Ratio v = unpacked_way(x[k]);
        m->sum[k] = joint(m->sum[k],reverse_way(v));
        m->power -= crossed(v,v).up;
    }
    m->n--;
}

/* A separation of whole epochs locates a change only to within an
 * interval. With the two directions fixed, the best cut maximises the
 * prefix sum of earlier minus later contacts. An interleaved split has
 * no such cut. In that case ask the two directions about each earlier
 * turn separately. The decision uses no return names. */
static bool refine(Arrival **v, size_t past, size_t count, Moment *source, Moment *stay,
                   Moment *away, size_t price, size_t n) {
    transport_project(away->axis,away->sum,n);
    if (!stay->n) {
        Ratio run = {0}, best = {0};
        size_t cut = 0;
        for (size_t i = 0; i+price < count; i++) {
            Ratio x = transport_dot_at(v[i]->direction,source->axis,n,1);
            Ratio y = transport_dot_at(v[i]->direction,away->axis,n,1);
            run = joint(run,joint(x,reverse_way(y)));
            if (higher(run,best)) best = run, cut = i+1;
        }
        for (size_t i = 0; i < count; i++) v[i]->outer = i >= cut;
    } else {
        transport_project(stay->axis,stay->sum,n);
        for (size_t i = 0; i < past; i++) {
            Ratio x = transport_dot_at(v[i]->direction,stay->axis,n,1);
            Ratio y = transport_dot_at(v[i]->direction,away->axis,n,1);
            v[i]->outer = higher(y,x);
        }
    }
    /* Only the older interval has already entered the moment. Remove
     * its departing members once. Neither interval touches earlier work. */
    Moment retained = empty(n), moved = empty(n);
    for (size_t i = 0; i < count; i++) {
        if (v[i]->outer) observe(&moved,v[i]->direction,n);
        else if (i >= past) observe(&retained,v[i]->direction,n);
    }
    if (source->n+count-past == moved.n) {
        clear(&retained), clear(&moved);
        return false;
    }
    for (size_t i = 0; i < past; i++) if (v[i]->outer) omit(source,v[i]->direction,n);
    clear(stay), clear(away);
    *stay = retained, *away = moved;
    return true;
}

static void release(Arrival *items, size_t count) {
    for (size_t i = 0; i < count; i++) {
        Arrival *a = items+i;
        free(a->frame), free(a->direction), free(a->impulse);
    }
    free(items);
}

/* At the close of an interval, compare candidate assignments in order.
 * The price for a change of direction is half the contact lost between
 * the two axes, scaled by the observed excess of stays over changes.
 * True alternation makes the price vanish. A run of one has two borders.
 * The dynamic program sees neither names nor label errors. */
static size_t distance(const word *a, const word *b, size_t n) {
    Ratio z = transport_dot_at(a,b,n,1);
    return CONTACT_ONE - z.up + z.down;
}

static void reconsider(Cohorts *s, size_t n) {
    size_t t = s->pending;
    if (!s->inertia || !(s->n >> 1) || !(t >> 1)) return;
    size_t changed = 0;
    for (size_t i = 1; i < t; i++) changed += s->recent[i-1].home != s->recent[i].home;
    size_t stayed = t-1-changed;
    if (!changed || changed >= stayed) return;
    /* Only the participating directions can compete for ownership.
     * There are at most t of these. */
    size_t *at = nought(t,sizeof *at), m = 0;
    for (size_t i = 0; i < t; i++) {
        size_t a = s->recent[i].home, j = 0;
        while (j < m && at[j] != a) j++;
        if (j == m) at[m++] = a;
    }
    size_t *price = nought(m*m,sizeof *price), *back = nought(m*t,sizeof *back);
    size_t *old = nought(m,sizeof *old), *now = nought(m,sizeof *now);
    for (size_t i = 0; i < m; i++)
        for (size_t j = 0; j < m; j++) if (i != j) {
            size_t cost = distance(s->population[at[i]].moment.axis,s->population[at[j]].moment.axis,n);
            price[i*m+j] = cost * (stayed-changed) / ((t-1)<<1);
        }
    for (size_t k = 0; k < t; k++) {
        for (size_t i = 0; i < m; i++) {
            size_t best = old[i], prev = i;
            for (size_t j = 0; j < m; j++) {
                size_t trial = old[j] + price[j*m+i];
                if (trial < best) best = trial, prev = j;
            }
            back[k*m+i] = prev;
            now[i] = best + distance(s->recent[k].direction,s->population[at[i]].moment.axis,n);
        }
        size_t *tmp = old; old = now; now = tmp;
    }
    size_t state = 0, first = t;
    for (size_t i = 1; i < m; i++) if (old[i] < old[state]) state = i;
    size_t *path = nought(t,sizeof *path);
    for (size_t k = t; k-- > 0;) {
        path[k] = at[state];
        if (path[k] != s->recent[k].home) first = k, s->reassigned++;
        state = back[k*m+state];
    }
    for (size_t k = t; k-- > first;) {
        Arrival *a = s->recent+k;
        withdraw(&s->population[a->home].fit,a);
    }
    for (size_t k = first; k < t; k++) {
        Arrival *a = s->recent+k;
        a->home = path[k];
        Comparisons *c = &s->population[a->home].fit;
        (void)comparisons_frame(c,a->frame);
        free(a->impulse);
        record_step(a,c,a->label);
        comparisons_hear(c,a->label);
        s->reversed++;
    }
    free(path), free(price), free(back), free(old), free(now), free(at);
}

static void settle(Cohorts *s) {
    size_t n = s->chart.times*s->chart.channels, old = s->n;
    reconsider(s,n);
    Arrival **v = nought(s->pending+s->prior_n,sizeof *v);
    for (size_t j = 0; j < old; j++) {
        size_t past = 0;
        for (size_t i = 0; i < s->prior_n; i++)
            if (s->prior[i].home == j) v[past++] = s->prior+i;
        size_t count = past;
        for (size_t i = 0; i < s->pending; i++)
            if (s->recent[i].home == j) v[count++] = s->recent+i;
        if (count == past) continue;
        Moment stay = empty(n), away = empty(n);
        Population *p = s->population+j;
        bool split = divide(v+past,count-past,&p->moment,&stay,&away,s->price,n);
        if (split && !s->single) split = refine(v,past,count,&p->moment,&stay,&away,s->price,n);
        accumulate(&p->moment,&stay,n);
        if (!split) accumulate(&p->moment,&away,n);
        else {
            size_t first = 0;
            while (first < count && !v[first]->outer) first++;
            for (size_t i = count; i-- > first;) withdraw(&p->fit,v[i]);
            size_t child = birth(s); /* can move the array */
            accumulate(&s->population[child].moment,&away,n);
            for (size_t i = first; i < count; i++) {
                Comparisons *dest = &s->population[v[i]->outer ? child : j].fit;
                (void)comparisons_frame(dest,v[i]->frame);
                comparisons_hear(dest,v[i]->label);
                s->reversed++, s->transferred += v[i]->outer;
            }
        }
        clear(&stay), clear(&away);
    }
    free(v);
    release(s->prior,s->prior_n);
    s->prior = NULL, s->prior_n = 0;
    /* A journal already used to transfer a turn is consumed. */
    if (s->single || old != s->n) release(s->recent,s->pending);
    else s->prior = s->recent, s->prior_n = s->pending;
    s->recent = NULL, s->pending = 0;
}

void cohorts_hear(Cohorts *s, size_t y) {
    if (!s->ready || y == NONE) refuse("a cohort answered twice");
    if (s->clock >= SIZE_MAX / (COMPARISON_UNIT*COMPARISON_UNIT)) refuse("a cohort beyond its carrier");
    s->ready = false;
    Comparisons *c = &s->population[s->selected].fit;
    s->clock++;
    if (s->stationary) { comparisons_hear(c,y); return; }
    if (!s->pending) {
        size_t places = hold_places(s->clock);
        s->width = places*places, s->price = places+places;
        s->recent = nought(s->width,sizeof *s->recent);
        if (s->width+s->prior_n > s->peak) s->peak = s->width+s->prior_n;
    }
    Arrival *a = s->recent+s->pending++;
    a->home = s->selected;
    retain(a,c,y,s->direction,s->chart.times*s->chart.channels);
    comparisons_hear(c,y);
    if (s->pending == s->width) settle(s);
}

const Comparisons *cohort_member(const Cohorts *s, size_t index) {
    if (index >= s->n) refuse("a population beyond the chart");
    return &s->population[index].fit;
}

void cohorts_free(Cohorts *s) {
    release(s->prior,s->prior_n);
    release(s->recent,s->pending);
    for (size_t j = 0; j < s->n; j++) {
        clear(&s->population[j].moment);
        comparisons_free(&s->population[j].fit);
    }
    free(s->population), free(s->direction);
    *s = (Cohorts){0};
}
