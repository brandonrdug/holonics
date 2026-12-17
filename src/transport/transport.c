#include "transport/transport.h"
#include <stdlib.h>
#include <string.h>

static size_t plus(size_t x, size_t y) { return hold_sum(x, y, "a path"); }
static size_t times(size_t x, size_t y) { return hold_product(x, y, "a path"); }
static size_t pairs(size_t n) { return n ? times(n, n - 1) >> 1 : 0; }

Trail passage_new(size_t n) {
    return (Trail){n, nought(n, sizeof(Ratio)), nought(pairs(n), sizeof(Ratio))};
}

void passage_free(Trail *p) {
    free(p->area);
    free(p->sum);
    *p = (Trail){0};
}

static void append(Trail *p, const Ratio *v, const Ratio *area) {
    for (size_t j = 0, k = 0; j < p->channels; j++) {
        for (size_t i = 0; i < j; i++, k++) {
            Ratio cross = joint(crossed(p->sum[i], v[j]), reverse_way(crossed(p->sum[j], v[i])));
            if (area) cross = joint(cross, area[k]);
            p->area[k] = joint(p->area[k], cross);
        }
    }
    for (size_t i = 0; i < p->channels; i++) p->sum[i] = joint(p->sum[i], v[i]);
}

void passage_add(Trail *p, const Ratio *step) { append(p, step, NULL); }
void passage_join(Trail *p, const Trail *next) {
    if (p->channels != next->channels) refuse("joining unlike paths");
    append(p, next->sum, next->area);
}

size_t transport_root(size_t n) {
    size_t x = 0;
    for (size_t k = (size_t)1 << ((SPAN_PLACES >> 1) - 1); k; k >>= 1)
        if ((x | k) * (x | k) <= n) x |= k;
    return x;
}

/* Reserve enough room that all the squares together fit a span. The same shift on every
 * coordinate preserves direction up to the places released. A silent view stays silent. */
void transport_project(word *out, const Ratio *x, size_t n) {
    size_t high = 0, energy = 0;
    for (size_t i = 0; i < n; i++) high |= x[i].up | x[i].down;
    size_t bits = hold_places(high), room = (SPAN_PLACES - hold_places(n)) >> 1;
    size_t shift = bits > room ? bits - room : 0;
    for (size_t i = 0; i < n; i++) {
        size_t a = (x[i].up | x[i].down) >> shift;
        energy += a*a;
    }
    size_t scale = energy ? transport_root(energy - 1) + 1 : 1;
    for (size_t i = 0; i < n; i++)
        out[i] = packed_way((Ratio){((x[i].up >> shift)*CONTACT_ONE)/scale, ((x[i].down >> shift)*CONTACT_ONE)/scale});
}

Chart transport_chart(size_t t, size_t d) {
    if (!d || !(t >> 1 >> 1)) refuse("a chart needs channels and room for two pairs of moments");
    Chart c = {t, d, 0, times(t, d)};
    c.width = plus(c.width, c.width);
    for (size_t k = 1; k <= (t >> 1 >> 1); k <<= 1) {
        c.width = plus(c.width, times(k, pairs(plus(d, 1))));
        c.levels++;
    }
    return c;
}

void transport_read(Chart c, const size_t *x, word *out) {
    size_t t = c.times, d = c.channels, n = times(t, d), total = 0;
    size_t *rows = nought(t, sizeof *rows), *cols = nought(d, sizeof *cols);
    Ratio *v = nought(n, sizeof *v);
    for (size_t k = 0; k < n; k++) {
        v[k].up = x[k];
        rows[k/d] = plus(rows[k/d], x[k]);
        cols[k%d] = plus(cols[k%d], x[k]);
        total = plus(total, x[k]);
    }
    transport_project(out, v, n);
    out += n;
    size_t energy = 0;
    for (size_t k = 0; k < n; k++) {
        v[k] = opposed(plus(times(n, x[k]), total), plus(times(t, rows[k/d]), times(d, cols[k%d])));
        energy = plus(energy, crossed(v[k], v[k]).up);
    }
    free(rows);
    free(cols);
    transport_project(out, v, n);
    out += n;

    /* At a leaf the clock is a channel of its own at the rms size of a difference. The
     * joins retain the cross terms even when both children's own areas are nought. */
    size_t leaves = (size_t)1 << (c.levels - 1), width = pairs(d + 1);
    Trail *path = nought(leaves, sizeof *path);
    Ratio *step = nought(d + 1, sizeof *step), *level = nought(times(leaves, width), sizeof *level);
    step[d].up = transport_root(energy / n);
    for (size_t j = 0; j < leaves; j++) {
        path[j] = passage_new(d + 1);
        for (size_t i = times(j, t)/leaves; i < times(j + 1, t)/leaves; i++) {
            memcpy(step, v + d*i, d * sizeof *step);
            passage_add(&path[j], step);
        }
    }
    for (size_t k = leaves; k; k >>= 1) {
        size_t stride = leaves / k;
        for (size_t j = 0; j < k; j++) {
            Trail *p = path + j*stride;
            if (stride > 1) passage_join(p, p + (stride >> 1));
            memcpy(level + j*width, p->area, width * sizeof *level);
        }
        transport_project(out + (k - 1)*width, level, k*width);
    }
    for (size_t j = 0; j < leaves; j++) passage_free(path + j);
    free(path);
    free(level);
    free(step);
    free(v);
}

static size_t view_at(Chart c, size_t view, size_t *start) {
    size_t n = c.times*c.channels;
    if (view <= 1) { *start = view*n; return n; }
    size_t parts = ((size_t)1 << (view - 1)) >> 1;
    *start = plus(n + n, times(parts - 1, pairs(c.channels + 1)));
    return parts*pairs(c.channels + 1);
}

word *transport_contacts(Card *card, Chart c, const word *paths, size_t count, size_t view) {
    if (!count || view > c.levels + 1) refuse("a contact outside the chart");
    size_t start, length = view_at(c, view, &start);
    size_t cells = times(count, count), bytes = times(cells, sizeof(word));
    if (cells > (word)-1) refuse("too many pairs for one launch");
    size_t room = times(times(count, length), sizeof(word));
    word *columns = nought(room, 1), *out = nought(bytes, 1);
    for (size_t j = 0; j < count; j++)
        for (size_t i = 0; i < length; i++) columns[i*count + j] = paths[j*c.width + start + i];
    ContactOps op = {card_alloc(card, room), card_alloc(card, bytes), count, length};
    card_put(card, op.data, columns, room);
    free(columns);
    card_run(card, "transport_dot", cells, (void *[]){&op});
    card_get(card, out, op.out, bytes);
    card_free(card, op.out);
    card_free(card, op.data);
    return out;
}

Ratio transport_cube(Ratio k) {
    return divided(crossed(crossed(k, k), k), CONTACT_ONE * CONTACT_ONE);
}

size_t transport_best(const Ratio *s, size_t n, size_t except) {
    size_t best = NONE;
    for (size_t i = 0; i < n; i++) if (i != except &&
        (best == NONE || s[i].up > s[best].up || s[i].down < s[best].down)) best = i;
    return best;
}

Return transport_return(const Ratio *s, size_t n, size_t y, Ratio self) {
    if (y >= n || n <= 1) refuse("a return needs a port and a rival");
    size_t b = transport_best(s, n, y);
    Ratio debt = joint((Ratio){CONTACT_ONE, 0}, joint(s[b], reverse_way(s[y])));
    size_t half = (debt.up >> 1) + (debt.up & 1);
    size_t mass = self.up ? plus(times(half, CONTACT_ONE), self.up - 1)/self.up : 0;
    return (Return){y, b, mass};
}

void transport_send(Ratio *s, Return r, Ratio k) {
    Ratio v = divided(crossed(k, (Ratio){r.mass, 0}), CONTACT_ONE);
    s[r.world] = joint(s[r.world], v);
    s[r.rival] = joint(s[r.rival], reverse_way(v));
}

static Ratio relate(Chart c, const word *x, const word *y) {
    Ratio areas = {0};
    for (size_t view = FIRST_AREA; view < c.levels + FIRST_AREA; view++) {
        size_t start, length = view_at(c, view, &start);
        areas = joint(areas, transport_dot_at(x+start, y+start, length, 1));
    }
    Ratio levels = transport_dot_at(x, y, c.times * c.channels, 1);
    return transport_cube(divided(joint(levels, divided(areas, c.levels)), 1 << 1));
}

size_t transport_step(Transport *m, const size_t *x, size_t world, Ratio *scores) {
    if (!m->chart.levels || m->ports <= 1) refuse("an uninitialised receiver");
    word *v = nought(m->chart.width, sizeof *v);
    transport_read(m->chart, x, v);
    memset(scores, 0, times(m->ports, sizeof *scores));
    for (size_t i = 0; i < m->n; i++)
        transport_send(scores, m->pulse[i], relate(m->chart, m->path[i], v));
    size_t said = transport_best(scores, m->ports, NONE);
    if (world != NONE) {
        Return r = transport_return(scores, m->ports, world, relate(m->chart, v, v));
        if (r.mass) {
            if (m->n == m->cap) {
                m->cap = room_past(plus(m->n, 1));
                m->pulse = resized(m->pulse, m->cap, sizeof *m->pulse);
                m->path = resized(m->path, m->cap, sizeof *m->path);
            }
            m->pulse[m->n] = r;
            m->path[m->n++] = v;
            return said;
        }
    }
    free(v);
    return said;
}

void transport_free(Transport *m) {
    for (size_t i = 0; i < m->n; i++) free(m->path[i]);
    free(m->path);
    free(m->pulse);
    *m = (Transport){0};
}

/* Direct form of the linear contact. Project those parts of each correction
 * that share a label into one covector as soon as they arrive. Model size
 * depends on the chart and port alphabet alone. */
struct Scale {
    size_t parts, areas, length;
    Ratio *w, *held;
    Evidence *against;
};

Resolution resolution_new(Chart c, size_t ports) {
    if (!c.levels || ports <= 1) refuse("a resolution needs a chart and ports");
    size_t stages = plus(c.levels, FIRST_AREA);
    if (stages > SPAN_PLACES) refuse("too many subdivisions of a path");
    Resolution r = {.chart=c, .ports=ports, .stages=stages, .scale=nought(stages, sizeof(Scale))};
    for (size_t j = 0; j < stages; j++) {
        Scale *a = r.scale+j;
        a->parts = j == stages-1 ? c.times : j ? (size_t)1 << (j-1) : 1;
        a->areas = j < c.levels ? j : c.levels;
        size_t width = times(pairs(c.channels+1), ((size_t)1 << a->areas) - 1);
        a->length = plus(times(a->parts, c.channels), width);
        size_t count = times(a->length, ports);
        a->w = nought(count, sizeof *a->w);
        a->against = nought(j, sizeof *a->against);
        r.cells = plus(r.cells, count);
    }
    return r;
}

size_t resolution_choice(const Resolution *r) {
    size_t kept = 0;
    for (size_t i = 1; i < r->stages; i++) if (preserve(r->scale[i].against[kept])) kept = i;
    return kept;
}

Evidence resolution_evidence(const Resolution *r, size_t i) {
    if (i >= r->stages) refuse("a scale beyond the chart");
    if (!i) return (Evidence){0};
    size_t kept = 0;
    for (size_t j = 1; j < i; j++) if (preserve(r->scale[j].against[kept])) kept = j;
    return r->scale[i].against[kept];
}

static Ratio read_block(const Ratio *w, const word *x, size_t n) {
    size_t up = 0, down = 0;
    for (size_t i = 0; i < n; i++) {
        Ratio z = crossed(w[i], unpacked_way(x[i]));
        up = plus(up, z.up);
        down = plus(down, z.down);
    }
    return divided(opposed(up, down), CONTACT_ONE);
}

static Ratio response(const Scale *a, size_t d, const Ratio *w, const word *x) {
    size_t offset = a->parts*d;
    Ratio raw = w ? read_block(w, x, offset) : transport_dot_at(x, x, offset, 1), area = {0};
    if (!a->areas) return raw;
    for (size_t j = 0; j < a->areas; j++) {
        size_t length = pairs(d+1) << j;
        Ratio v = w ? read_block(w+offset, x+offset, length) : transport_dot_at(x+offset, x+offset, length, 1);
        area = joint(area, v);
        offset += length;
    }
    return divided(joint(raw, divided(area, a->areas)), 1 << 1);
}

static void deposit(Scale *a, const word *x, Return impulse) {
    Ratio *u = a->w + impulse.world*a->length, *v = a->w + impulse.rival*a->length;
    for (size_t i = 0; i < a->length; i++) {
        Ratio z = divided(crossed(unpacked_way(x[i]), (Ratio){impulse.mass, 0}), CONTACT_ONE);
        u[i] = joint(u[i], z);
        v[i] = joint(v[i], reverse_way(z));
    }
}

/* Judge every challenger from the same side of a time cut. The weights
 * used to answer and learn are always current. Only the vote is held. */
static void freeze(Resolution *r) {
    for (size_t j = 0; j < r->stages; j++) {
        Scale *a = r->scale+j;
        size_t n = times(a->length, r->ports);
        if (!a->held) a->held = nought(n, sizeof *a->held);
        memcpy(a->held, a->w, times(n, sizeof *a->w));
    }
}

static bool starts_block(Resolution *r) {
    bool start = !r->remaining;
    r->heard = plus(r->heard, 1);
    if (start) r->remaining = hold_places(r->heard);
    r->remaining--;
    return start;
}

/* Stage zero sees the total. Then the whole area, the two halves, and
 * successively finer mass and area, finally all the original readings.
 * The global contrast and the clock are computed once for all partitions. */
static size_t resolve(Resolution *r, const size_t *x, const word *views, size_t world, size_t *trace, size_t *vote) {
    Chart c = r->chart;
    size_t d = c.channels, t = c.times, n = d*t, choice = resolution_choice(r);
    word *tmp = nought(c.width, sizeof *tmp);
    Ratio *mass = nought(n, sizeof *mass), *s = nought(r->ports, sizeof *s);
    size_t said = NONE;
    size_t guesses[SPAN_PLACES];
    for (size_t j = 0; j < r->stages; j++) {
        Scale *a = r->scale+j;
        if (world == NONE && !trace && j != choice) continue;
        size_t m = a->parts*d;
        if (a->parts == t) memcpy(tmp, views, n * sizeof *tmp);
        else {
            memset(mass, 0, m * sizeof *mass);
            for (size_t b = 0; b < a->parts; b++)
                for (size_t i = times(b,t)/a->parts; i < times(b+1,t)/a->parts; i++)
                    for (size_t h = 0; h < d; h++) mass[b*d+h].up = plus(mass[b*d+h].up, x[i*d+h]);
            transport_project(tmp, mass, m);
        }
        memcpy(tmp+m, views+n+n, (a->length-m)*sizeof *tmp);
        if (vote) {
            for (size_t h = 0; h < r->ports; h++) s[h] = response(a, d, a->held+h*a->length, tmp);
            guesses[j] = transport_best(s, r->ports, NONE);
            if (j == choice) *vote = guesses[j];
        }
        for (size_t h = 0; h < r->ports; h++) s[h] = response(a, d, a->w+h*a->length, tmp);
        size_t y = transport_best(s, r->ports, NONE);
        if (trace) trace[j] = y;
        if (!vote) guesses[j] = y;
        if (world != NONE) {
            for (size_t i = 0; i < j; i++) witness(a->against+i, guesses[j] == world, guesses[i] == world);
            Return delta = transport_return(s, r->ports, world, response(a, d, NULL, tmp));
            if (delta.mass) deposit(a, tmp, delta);
        }
        if (j == choice) said = y;
    }
    free(s);
    free(tmp);
    free(mass);
    return said;
}

size_t resolution_step(Resolution *r, const size_t *x, size_t world, size_t *trace) {
    word *views = nought(r->chart.width, sizeof *views);
    transport_read(r->chart, x, views);
    if (world != NONE && starts_block(r)) freeze(r);
    size_t vote;
    size_t said = resolve(r, x, views, world, trace, world == NONE ? NULL : &vote);
    free(views);
    return said;
}

void resolution_free(Resolution *r) {
    for (size_t j = 0; j < r->stages; j++) { free(r->scale[j].against); free(r->scale[j].w); free(r->scale[j].held); }
    free(r->scale);
    *r = (Resolution){0};
}

Branch branch_new(Chart c, size_t ports) {
    size_t cells = times(c.times, c.channels);
    return (Branch){
        .parent = resolution_new(c, ports), .left = resolution_new(c, ports), .right = resolution_new(c, ports),
        .saved = resolution_new(c, ports), .moments = nought(plus(cells,cells), sizeof(Ratio)),
        .sum = nought(plus(cells,cells), sizeof(Ratio)), .direction = nought(plus(cells,cells), sizeof(word))};
}

/* Incremental spherical two-means on the first, unlabelled view. Counts of
 * examples only affect the two directions. Equal scores prefer the first. */
static size_t route(const Branch *b, const word *v, size_t n) {
    if (!b->arrivals[0]) return 0;
    if (!b->arrivals[1]) return 1;
    Ratio a = transport_dot_at(v, b->direction, n, 1);
    Ratio c = transport_dot_at(v, b->direction+n, n, 1);
    return c.up > a.up ? 1 : 0;
}

/* A late change of geometry must be able to contest even a long run of
 * agreements. Compare a new block to the preceding population, using only
 * its first and second moments. Both mean vectors have length at most Q.
 * The within-block variances below use the actual lengths after projection. */
static void copy_fit(Resolution *dst, const Resolution *src) {
    dst->heard = src->heard;
    dst->remaining = 0;
    for (size_t j = 0; j < dst->stages; j++) {
        Scale *a = dst->scale+j, *c = src->scale+j;
        memcpy(a->against, c->against, times(j,sizeof *a->against));
        memcpy(a->w, c->w, times(times(a->length,dst->ports), sizeof *a->w));
    }
}

static void observe(Branch *b, const word *v, size_t n) {
    if (b->change || b->stationary) return;
    Ratio *early = b->moments, *later = early+n;
    b->recent++;
    for (size_t i = 0; i < n; i++) {
        Ratio a = unpacked_way(v[i]);
        later[i] = joint(later[i], a);
        b->recent_power = plus(b->recent_power, times(a.up,a.up));
    }
    if (b->recent < hold_places(plus(b->past,1))) return;
    size_t spread = 0, difference = 0, e = 0, l = 0;
    if (b->past) {
        for (size_t i = 0; i < n; i++) {
            size_t x = early[i].up/b->past, y = later[i].up/b->recent;
            e = plus(e, times(x,x));
            l = plus(l, times(y,y));
            Ratio gap = opposed(x,y);
            difference = plus(difference, crossed(gap,gap).up);
        }
        spread = plus(b->past_power/b->past-e, b->recent_power/b->recent-l);
    }
    if (b->past && plus(difference,difference) > spread) b->run++;
    else b->run = 0;
    if (preserve((Evidence){.wins=b->run})) {
        b->change = plus(b->past, b->recent);
        b->parent.remaining = 0;
        copy_fit(&b->left, &b->saved);
        resolution_free(&b->right);
        b->right = resolution_new(b->parent.chart, b->parent.ports);
        memcpy(b->sum, early, times(plus(n,n), sizeof *early));
        transport_project(b->direction, early, n);
        transport_project(b->direction+n, later, n);
        b->arrivals[0] = b->past;
        b->arrivals[1] = b->recent;
        b->split = (Evidence){0};
    }
    for (size_t i = 0; i < n; i++) {
        early[i] = joint(early[i],later[i]);
        later[i] = (Ratio){0};
    }
    b->past = plus(b->past,b->recent);
    b->past_power = plus(b->past_power,b->recent_power);
    b->recent = b->recent_power = 0;
}

/* After a sustained displacement the two populations have different fallbacks.
 * Protect the older fit on its side until the pooled learner beats it there.
 * On new ground start pooled and ask the fresh fit to earn its place. */
bool branch_separate(const Branch *b, size_t side) {
    if (!b->change) return preserve(b->split);
    return side ? preserve(b->latter) : !preserve(b->former);
}

size_t branch_step(Branch *b, const size_t *x, size_t world, Reading *reading, size_t *parent_trace) {
    if (b->sealed && (world != NONE || parent_trace || reading)) refuse("a sealed receiver only answers");
    Chart c = b->parent.chart;
    size_t n = times(c.times, c.channels);
    word *v = nought(c.width, sizeof *v);
    transport_read(c, x, v);
    size_t side = b->direction ? route(b, v, n) : 0;
    bool fork = branch_separate(b, side);
    if (world != NONE && !b->change && !b->stationary && !b->recent && !b->run)
        copy_fit(&b->saved, &b->parent);
    Resolution *child = side ? &b->right : &b->left;
    size_t stage = resolution_choice(fork ? child : &b->parent);
    bool hold = world != NONE && !b->immediate;
    if (hold && starts_block(&b->parent)) {
        freeze(&b->parent);
        freeze(&b->left);
        freeze(&b->right);
    }
    size_t first = NONE, second = NONE, one = NONE, two = NONE;
    if (!b->sealed || !fork) first = resolve(&b->parent, x, v, world, parent_trace, hold ? &one : NULL);
    bool protect = b->change && !side && !b->revisited;
    if (!b->sealed || fork) second = resolve(child, x, v, protect ? NONE : world, NULL, hold ? &two : NULL);
    if (reading) *reading = (Reading){first, second, side, stage};
    if (world != NONE) {
        if (!hold) one = first, two = second;
        witness(&b->split, two == world, one == world);
        if (b->change) {
            if (!side && !protect) witness(&b->former, one == world, two == world);
            if (side) witness(&b->latter, two == world, one == world);
            witness(&b->returns, !side, side != 0);
            if (++b->clock >= hold_places(b->past)) {
                b->revisited = preserve(b->returns);
                b->returns = (Evidence){0};
                b->clock = 0;
            }
        }
        if (protect) { free(v); return fork ? second : first; }
        b->arrivals[side] = plus(b->arrivals[side], 1);
        Ratio *sum = b->sum + side*n;
        for (size_t i = 0; i < n; i++) sum[i] = joint(sum[i], unpacked_way(v[i]));
        transport_project(b->direction + side*n, sum, n);
        observe(b, v, n);
    }
    free(v);
    return fork ? second : first;
}

static void release_scales(Resolution *r, bool keep) {
    size_t choice = keep ? resolution_choice(r) : NONE;
    for (size_t i = 0; i < r->stages; i++) {
        free(r->scale[i].held);
        r->scale[i].held = NULL;
    }
    for (size_t i = 0; i < r->stages; i++) if (i != choice) {
        free(r->scale[i].w);
        r->scale[i].w = NULL;
        r->cells -= r->ports*r->scale[i].length;
    }
}

void branch_seal(Branch *b) {
    if (b->sealed) return;
    bool left = branch_separate(b,0), right = branch_separate(b,1);
    release_scales(&b->parent, !left || !right);
    release_scales(&b->left, left);
    release_scales(&b->right, right);
    free(b->sum);
    b->sum = NULL;
    if (!left && !right) { free(b->direction); b->direction = NULL; }
    resolution_free(&b->saved);
    free(b->moments);
    b->moments = NULL;
    b->sealed = true;
}

void branch_free(Branch *b) {
    resolution_free(&b->saved);
    free(b->moments);
    resolution_free(&b->parent);
    resolution_free(&b->left);
    resolution_free(&b->right);
    free(b->sum);
    free(b->direction);
    *b = (Branch){0};
}
