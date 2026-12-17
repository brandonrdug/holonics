/* transport.c: oriented-area path transport, order-invariant Resolution,
 * arbitrary-K MembranePool, and Holarchy AreaKnower. */
#include "transport/transport.h"
#include <stdlib.h>
#include <string.h>

static size_t plus(size_t x, size_t y) { return hold_sum(x, y, "a path"); }
static size_t times(size_t x, size_t y) { return hold_product(x, y, "a path"); }
static size_t pairs(size_t n) { return n ? times(n, n - 1) >> 1 : 0; }

Trail trail_new(size_t n) {
    return (Trail){n, nought(n, sizeof(Ratio)), nought(pairs(n), sizeof(Ratio))};
}

void trail_free(Trail *p) {
    free(p->area);
    free(p->sum);
    *p = (Trail){0};
}

static void append_trail(Trail *p, const Ratio *v, const Ratio *area) {
    for (size_t j = 0, k = 0; j < p->channels; j++) {
        for (size_t i = 0; i < j; i++, k++) {
            Ratio cross = joint(crossed(p->sum[i], v[j]), reverse_way(crossed(p->sum[j], v[i])));
            if (area) cross = joint(cross, area[k]);
            p->area[k] = joint(p->area[k], cross);
        }
    }
    for (size_t i = 0; i < p->channels; i++) p->sum[i] = joint(p->sum[i], v[i]);
}

void trail_add(Trail *p, const Ratio *step) { append_trail(p, step, NULL); }
void trail_join(Trail *p, const Trail *next) {
    if (p->channels != next->channels) refuse("joining unlike paths");
    append_trail(p, next->sum, next->area);
}

size_t transport_root(size_t n) {
    size_t x = 0;
    for (size_t k = (size_t)1 << ((SPAN_PLACES >> 1) - 1); k; k >>= 1)
        if ((x | k) * (x | k) <= n) x |= k;
    return x;
}

static void project(word *out, const Ratio *x, size_t n) {
    size_t high = 0, energy = 0;
    for (size_t i = 0; i < n; i++) high |= x[i].up | x[i].down;
    size_t bits = hold_places(high), room = (SPAN_PLACES - hold_places(n)) >> 1;
    size_t shift = bits > room ? bits - room : 0;
    for (size_t i = 0; i < n; i++) {
        size_t a = (x[i].up | x[i].down) >> shift;
        energy += a * a;
    }
    size_t scale = energy ? transport_root(energy - 1) + 1 : 1;
    for (size_t i = 0; i < n; i++)
        out[i] = packed_way((Ratio){((x[i].up >> shift) * CONTACT_ONE) / scale, ((x[i].down >> shift) * CONTACT_ONE) / scale});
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
        rows[k / d] = plus(rows[k / d], x[k]);
        cols[k % d] = plus(cols[k % d], x[k]);
        total = plus(total, x[k]);
    }
    project(out, v, n);
    out += n;
    size_t energy = 0;
    for (size_t k = 0; k < n; k++) {
        v[k] = opposed(plus(times(n, x[k]), total), plus(times(t, rows[k / d]), times(d, cols[k % d])));
        energy = plus(energy, crossed(v[k], v[k]).up);
    }
    free(rows);
    free(cols);
    project(out, v, n);
    out += n;

    size_t leaves = (size_t)1 << (c.levels - 1), width = pairs(d + 1);
    Trail *path = nought(leaves, sizeof *path);
    Ratio *step = nought(d + 1, sizeof *step), *level = nought(times(leaves, width), sizeof *level);
    step[d].up = transport_root(energy / n);
    for (size_t j = 0; j < leaves; j++) {
        path[j] = trail_new(d + 1);
        for (size_t i = times(j, t) / leaves; i < times(j + 1, t) / leaves; i++) {
            memcpy(step, v + d * i, d * sizeof *step);
            trail_add(&path[j], step);
        }
    }
    for (size_t k = leaves; k; k >>= 1) {
        size_t stride = leaves / k;
        for (size_t j = 0; j < k; j++) {
            Trail *p = path + j * stride;
            if (stride > 1) trail_join(p, p + (stride >> 1));
            memcpy(level + j * width, p->area, width * sizeof *level);
        }
        project(out + (k - 1) * width, level, k * width);
    }
    for (size_t j = 0; j < leaves; j++) trail_free(path + j);
    free(path);
    free(level);
    free(step);
    free(v);
}

static size_t view_at(Chart c, size_t view, size_t *start) {
    size_t n = c.times * c.channels;
    if (view <= 1) { *start = view * n; return n; }
    size_t parts = ((size_t)1 << (view - 1)) >> 1;
    *start = plus(n + n, times(parts - 1, pairs(c.channels + 1)));
    return parts * pairs(c.channels + 1);
}

word *transport_contacts(Card *card, Chart c, const word *paths, size_t count, size_t view) {
    if (!count || view > c.levels + 1) refuse("a contact outside the chart");
    size_t start, length = view_at(c, view, &start);
    size_t cells = times(count, count), bytes = times(cells, sizeof(word));
    if (cells > (word)-1) refuse("too many pairs for one launch");
    size_t room = times(times(count, length), sizeof(word));
    word *columns = nought(room, 1), *out = nought(bytes, 1);
    for (size_t j = 0; j < count; j++)
        for (size_t i = 0; i < length; i++) columns[i * count + j] = paths[j * c.width + start + i];
    ContactOps op = {card_alloc(card, room), card_alloc(card, bytes), count, length};
    card_put(card, op.data, columns, room);
    free(columns);
    card_run(card, "transport_dot", cells, (void *[]){&op});
    card_get(card, out, op.out, bytes);
    card_free(card, op.out);
    card_free(card, op.data);
    return out;
}

size_t transport_best(const Ratio *s, size_t n, size_t except) {
    size_t best = NONE;
    for (size_t i = 0; i < n; i++)
        if (i != except && (best == NONE || ratio_greater(s[i], s[best]))) best = i;
    return best;
}

Return transport_return(const Ratio *s, size_t n, size_t y, Ratio self, bool damped) {
    if (y >= n || n <= 1) refuse("a return needs a port and a rival");
    size_t b = transport_best(s, n, y);
    Ratio debt = joint((Ratio){CONTACT_ONE, 0}, joint(s[b], reverse_way(s[y])));
    if (!debt.up) return (Return){y, b, 0};
    size_t half = (debt.up >> 1) + (debt.up & 1);
    size_t denom = damped ? plus(self.up, CONTACT_ONE) : self.up;
    size_t mass = denom ? plus(times(half, CONTACT_ONE), denom - 1) / denom : 0;
    return (Return){y, b, mass};
}

/* ---- Resolution: multi-scale covectors with dynamic ports, PA-II damping, and lazy Polyak averaging ---- */

struct Scale {
    size_t parts, areas, length;
    Ratio *w, *held, *avg;
    size_t *last_t;
    Evidence *against;
};

Resolution resolution_new(Chart c, size_t ports, bool damped, bool averaged) {
    if (!c.levels) refuse("a resolution needs a chart");
    size_t stages = plus(c.levels, FIRST_AREA);
    if (stages > SPAN_PLACES) refuse("too many subdivisions of a path");
    size_t cap = ports ? room_past(ports) : (size_t)1 << 1;
    Resolution r = {.chart = c, .ports = ports, .cap = cap, .stages = stages, .damped = damped, .averaged = averaged,
                    .scale = nought(stages, sizeof(Scale))};
    for (size_t j = 0; j < stages; j++) {
        Scale *a = r.scale + j;
        a->parts = j == stages - 1 ? c.times : j ? (size_t)1 << (j - 1) : 1;
        a->areas = j < c.levels ? j : c.levels;
        size_t width = times(pairs(c.channels + 1), ((size_t)1 << a->areas) - 1);
        a->length = plus(times(a->parts, c.channels), width);
        size_t count = times(a->length, cap);
        a->w = nought(count, sizeof *a->w);
        if (averaged) a->avg = nought(count, sizeof *a->avg), a->last_t = nought(cap, sizeof *a->last_t);
        a->against = nought(j, sizeof *a->against);
        r.cells = plus(r.cells, times(a->length, ports));
    }
    return r;
}

void resolution_grow(Resolution *r, size_t ports) {
    if (ports <= r->ports) return;
    size_t old_ports = r->ports;
    if (ports > r->cap) {
        size_t ncap = room_past(ports);
        for (size_t j = 0; j < r->stages; j++) {
            Scale *a = r->scale + j;
            if (!a->w) continue;
            size_t old_n = times(a->length, r->cap), new_n = times(a->length, ncap);
            Ratio *nw = nought(new_n, sizeof *nw);
            memcpy(nw, a->w, times(old_n, sizeof *nw));
            free(a->w), a->w = nw;
            if (a->held) {
                Ratio *nh = nought(new_n, sizeof *nh);
                memcpy(nh, a->held, times(old_n, sizeof *nh));
                free(a->held), a->held = nh;
            }
            if (a->avg) {
                Ratio *na = nought(new_n, sizeof *na);
                memcpy(na, a->avg, times(old_n, sizeof *na));
                free(a->avg), a->avg = na;
                size_t *nt = nought(ncap, sizeof *nt);
                memcpy(nt, a->last_t, times(r->cap, sizeof *nt));
                free(a->last_t), a->last_t = nt;
            }
        }
        r->cap = ncap;
    }
    for (size_t j = 0; j < r->stages; j++)
        if (r->scale[j].w) r->cells = plus(r->cells, times(r->scale[j].length, ports - old_ports));
    r->ports = ports;
}

size_t resolution_choice(const Resolution *r) {
    size_t kept = 0;
    for (size_t i = 1; i < r->stages; i++)
        if (preserve(r->scale[i].against[kept])) kept = i;
    return kept;
}

Evidence resolution_evidence(const Resolution *r, size_t i) {
    if (i >= r->stages) refuse("a scale beyond the chart");
    if (!i) return (Evidence){0};
    size_t kept = 0;
    for (size_t j = 1; j < i; j++)
        if (preserve(r->scale[j].against[kept])) kept = j;
    return r->scale[i].against[kept];
}

static Ratio read_block(const Ratio *w, const word *x, size_t n, size_t div) {
    size_t up = 0, down = 0;
    for (size_t i = 0; i < n; i++) {
        Ratio wi = div > 1 ? divided(w[i], div) : w[i];
        Ratio z = crossed(wi, unpacked_way(x[i]));
        up = plus(up, z.up);
        down = plus(down, z.down);
    }
    return divided(opposed(up, down), CONTACT_ONE);
}

static Ratio response(const Scale *a, size_t d, const Ratio *w, const word *x, size_t div) {
    size_t offset = a->parts * d;
    Ratio raw = w ? read_block(w, x, offset, div) : transport_dot_at(x, x, offset, 1), area = {0};
    if (!a->areas) return raw;
    for (size_t j = 0; j < a->areas; j++) {
        size_t length = pairs(d + 1) << j;
        Ratio v = w ? read_block(w + offset, x + offset, length, div) : transport_dot_at(x + offset, x + offset, length, 1);
        area = joint(area, v);
        offset += length;
    }
    return divided(joint(raw, divided(area, a->areas)), 1 << 1);
}

static void flush_avg_port(Scale *a, size_t p, size_t now) {
    if (!a->avg || now <= a->last_t[p]) return;
    size_t dt = now - a->last_t[p];
    Ratio *wp = a->w + p * a->length, *ap = a->avg + p * a->length;
    for (size_t i = 0; i < a->length; i++)
        if (wp[i].up || wp[i].down) ap[i] = joint(ap[i], crossed(wp[i], (Ratio){dt, 0}));
    a->last_t[p] = now;
}

static void deposit(Scale *a, const word *x, Return impulse, size_t now) {
    if (a->avg) flush_avg_port(a, impulse.world, now), flush_avg_port(a, impulse.rival, now);
    Ratio *u = a->w + impulse.world * a->length, *v = a->w + impulse.rival * a->length;
    for (size_t i = 0; i < a->length; i++) {
        Ratio z = divided(crossed(unpacked_way(x[i]), (Ratio){impulse.mass, 0}), CONTACT_ONE);
        u[i] = joint(u[i], z);
        v[i] = joint(v[i], reverse_way(z));
    }
}

static void freeze_res(Resolution *r) {
    for (size_t j = 0; j < r->stages; j++) {
        Scale *a = r->scale + j;
        if (!a->w) continue;
        size_t n = times(a->length, r->cap);
        if (!a->held) a->held = nought(n, sizeof *a->held);
        if (a->avg && r->heard) {
            for (size_t p = 0; p < r->ports; p++) {
                flush_avg_port(a, p, r->heard);
                Ratio *ap = a->avg + p * a->length, *hp = a->held + p * a->length;
                for (size_t i = 0; i < a->length; i++) hp[i] = divided(ap[i], r->heard);
            }
        } else {
            memcpy(a->held, a->w, times(times(a->length, r->ports), sizeof *a->w));
        }
    }
}

static bool starts_block(Resolution *r) {
    bool start = !r->remaining;
    r->heard = plus(r->heard, 1);
    if (start) r->remaining = hold_places(r->heard);
    r->remaining--;
    return start;
}

static size_t resolve_res(Resolution *r, const size_t *x, const word *views, size_t world, size_t *trace, size_t *vote, Ratio *scores_out) {
    if (world != NONE && world >= r->ports) resolution_grow(r, plus(world, 1));
    if (!r->ports) return NONE;
    Chart c = r->chart;
    size_t d = c.channels, t = c.times, n = d * t, choice = resolution_choice(r);
    word *tmp = nought(c.width, sizeof *tmp);
    Ratio *mass = nought(n, sizeof *mass), *s = nought(r->ports, sizeof *s);
    size_t said = NONE;
    size_t guesses[SPAN_PLACES];
    for (size_t j = 0; j < r->stages; j++) {
        Scale *a = r->scale + j;
        if (world == NONE && !trace && j != choice) continue;
        size_t m = a->parts * d;
        if (a->parts == t) memcpy(tmp, views, n * sizeof *tmp);
        else {
            memset(mass, 0, m * sizeof *mass);
            for (size_t b = 0; b < a->parts; b++)
                for (size_t i = times(b, t) / a->parts; i < times(b + 1, t) / a->parts; i++)
                    for (size_t h = 0; h < d; h++) mass[b * d + h].up = plus(mass[b * d + h].up, x[i * d + h]);
            project(tmp, mass, m);
        }
        memcpy(tmp + m, views + n + n, (a->length - m) * sizeof *tmp);
        if (vote) {
            const Ratio *src = a->held ? a->held : a->w;
            for (size_t h = 0; h < r->ports; h++) s[h] = response(a, d, src + h * a->length, tmp, 1);
            guesses[j] = transport_best(s, r->ports, NONE);
            if (j == choice) *vote = guesses[j];
        }
        /* For read-only inference (world == NONE) with averaging enabled, score using exact Polyak average. */
        if (world == NONE && a->avg && r->heard) {
            for (size_t h = 0; h < r->ports; h++) {
                flush_avg_port(a, h, r->heard);
                s[h] = response(a, d, a->avg + h * a->length, tmp, r->heard);
            }
        } else {
            for (size_t h = 0; h < r->ports; h++) s[h] = response(a, d, a->w + h * a->length, tmp, 1);
        }
        size_t y = transport_best(s, r->ports, NONE);
        if (trace) trace[j] = y;
        if (!vote) guesses[j] = y;
        if (j == choice) {
            said = y;
            if (scores_out) memcpy(scores_out, s, times(r->ports, sizeof *s));
        }
        if (world != NONE && r->ports > 1) {
            for (size_t i = 0; i < j; i++) witness(a->against + i, guesses[j] == world, guesses[i] == world);
            Return delta = transport_return(s, r->ports, world, response(a, d, NULL, tmp, 1), r->damped);
            if (delta.mass) deposit(a, tmp, delta, r->heard);
        }
    }
    free(s);
    free(tmp);
    free(mass);
    return said;
}

size_t resolution_step(Resolution *r, const size_t *x, size_t world, size_t *trace, Ratio *scores_out) {
    word *views = nought(r->chart.width, sizeof *views);
    transport_read(r->chart, x, views);
    if (world != NONE && starts_block(r)) freeze_res(r);
    size_t vote = NONE;
    size_t said = resolve_res(r, x, views, world, trace, world == NONE ? NULL : &vote, scores_out);
    free(views);
    return said;
}

void resolution_free(Resolution *r) {
    for (size_t j = 0; j < r->stages; j++) {
        free(r->scale[j].against);
        free(r->scale[j].w);
        free(r->scale[j].held);
        free(r->scale[j].avg);
        free(r->scale[j].last_t);
    }
    free(r->scale);
    *r = (Resolution){0};
}

static void copy_fit(Resolution *dst, const Resolution *src) {
    if (dst->ports < src->ports) resolution_grow(dst, src->ports);
    dst->heard = src->heard;
    dst->remaining = 0;
    for (size_t j = 0; j < dst->stages; j++) {
        Scale *a = dst->scale + j, *c = src->scale + j;
        memcpy(a->against, c->against, times(j, sizeof *a->against));
        if (a->w && c->w) memcpy(a->w, c->w, times(times(a->length, dst->ports), sizeof *a->w));
        if (a->avg && c->avg) {
            memcpy(a->avg, c->avg, times(times(a->length, dst->ports), sizeof *a->avg));
            memcpy(a->last_t, c->last_t, times(dst->ports, sizeof *a->last_t));
        }
    }
}

/* ---- MembranePool: arbitrary-K self-spawning sensory membranes ---- */

static Membrane membrane_make(Chart c, size_t ports, bool damped, bool averaged) {
    size_t cells = times(c.times, c.channels);
    return (Membrane){
        .fit = resolution_new(c, ports, damped, averaged),
        .snap = resolution_new(c, ports, damped, averaged),
        .sum = nought(cells, sizeof(Ratio)),
        .moments = nought(plus(cells, cells), sizeof(Ratio)),
        .dir = nought(cells, sizeof(word)),
    };
}

static void membrane_free(Membrane *m) {
    resolution_free(&m->fit);
    resolution_free(&m->snap);
    free(m->sum);
    free(m->moments);
    free(m->dir);
    *m = (Membrane){0};
}

MembranePool pool_new(Chart c, size_t ports, bool damped, bool averaged) {
    size_t init_k = (size_t)1 << 1;
    MembranePool p = {
        .chart = c, .ports = ports, .n_mem = init_k, .mem_cap = init_k,
        .damped = damped, .averaged = averaged,
        .parent = resolution_new(c, ports, damped, averaged),
        .mem = nought(init_k, sizeof(Membrane)),
    };
    for (size_t i = 0; i < init_k; i++) p.mem[i] = membrane_make(c, ports, damped, averaged);
    return p;
}

void pool_grow(MembranePool *p, size_t ports) {
    if (ports <= p->ports) return;
    resolution_grow(&p->parent, ports);
    for (size_t i = 0; i < p->n_mem; i++) {
        resolution_grow(&p->mem[i].fit, ports);
        if (!p->sealed) resolution_grow(&p->mem[i].snap, ports);
    }
    p->ports = ports;
}

static size_t route_pool(const MembranePool *p, const word *v, size_t n) {
    for (size_t i = 0; i < p->n_mem; i++)
        if (!p->mem[i].arrivals) return i;
    size_t best = 0;
    Ratio high = transport_dot_at(v, p->mem[0].dir, n, 1);
    for (size_t i = 1; i < p->n_mem; i++) {
        Ratio d = transport_dot_at(v, p->mem[i].dir, n, 1);
        if (ratio_greater(d, high)) high = d, best = i;
    }
    return best;
}

bool pool_uses_membrane(const MembranePool *p, size_t m) {
    if (m >= p->n_mem) return false;
    const Membrane *mem = &p->mem[m];
    if (mem->protect && !mem->revisited) return true;
    return preserve(mem->vs_parent);
}

static size_t spawn_membrane(MembranePool *p, const Ratio *later, size_t recent) {
    size_t n = times(p->chart.times, p->chart.channels);
    if (p->n_mem == p->mem_cap) {
        size_t ncap = room_past(plus(p->n_mem, 1));
        Membrane *nm = nought(ncap, sizeof *nm);
        memcpy(nm, p->mem, times(p->n_mem, sizeof *nm));
        free(p->mem), p->mem = nm, p->mem_cap = ncap;
    }
    size_t idx = p->n_mem++;
    Membrane *m = &p->mem[idx];
    *m = membrane_make(p->chart, p->ports, p->damped, p->averaged);
    memcpy(m->sum, later, times(n, sizeof *later));
    project(m->dir, later, n);
    m->arrivals = recent;
    m->spawned_at = p->clock;
    return idx;
}

static void observe_membrane(MembranePool *p, size_t idx, const word *v, size_t n) {
    if (p->stationary) return;
    Membrane *m = &p->mem[idx];
    Ratio *early = m->moments, *later = early + n;
    m->recent++;
    for (size_t i = 0; i < n; i++) {
        Ratio a = unpacked_way(v[i]);
        later[i] = joint(later[i], a);
        m->recent_power = plus(m->recent_power, times(a.up, a.up));
    }
    if (m->recent < hold_places(plus(m->past, 1))) return;
    size_t spread = 0, difference = 0, e = 0, l = 0;
    if (m->past) {
        for (size_t i = 0; i < n; i++) {
            size_t x = early[i].up / m->past, y = later[i].up / m->recent;
            e = plus(e, times(x, x));
            l = plus(l, times(y, y));
            Ratio gap = opposed(x, y);
            difference = plus(difference, crossed(gap, gap).up);
        }
        size_t ve = m->past_power / m->past > e ? m->past_power / m->past - e : 0;
        size_t vl = m->recent_power / m->recent > l ? m->recent_power / m->recent - l : 0;
        spread = plus(ve, vl);
    }
    /* Sustained between-regime jump: squared mean shift beats average within-block spread
     * (2 * ||mu_e - mu_l||^2 > var_e + var_l). When the membrane is already protected, never
     * fold a displaced block into `early` and never overwrite its snapshot: spawn mem[n_mem++]! */
    if (m->past && plus(difference, difference) > spread) m->run++;
    else m->run = 0;
    if (preserve((Evidence){.wins = m->run})) {
        p->changes++;
        p->parent.remaining = 0;
        bool locked = m->protect && !m->revisited;
        if (!locked) {
            if (m->has_snap) copy_fit(&m->fit, &m->snap);
            m->protect = true;
            m->revisited = false;
            m->vs_parent = (Evidence){0};
            m->returns = (Evidence){0};
            m->clock = 0;
            memcpy(m->sum, early, times(n, sizeof *early));
            project(m->dir, early, n);
            m->arrivals = m->past;
        }
        /* Protect any sibling membrane that was deferring to `parent` before the shift so
         * `parent`'s subsequent adaptation to the new regime cannot erase that sibling's regime. */
        for (size_t k = 0; k < p->n_mem; k++) {
            if (k == idx) continue;
            Membrane *s = &p->mem[k];
            if (!s->protect && !preserve(s->vs_parent) && s->has_snap) {
                copy_fit(&s->fit, &s->snap);
                s->protect = true, s->revisited = false, s->vs_parent = (Evidence){0}, s->returns = (Evidence){0}, s->clock = 0;
            }
        }
        m->run = 0;
        if (p->changes == 1 && p->n_mem == ((size_t)1 << 1)) {
            size_t other = idx ^ 1;
            if (!preserve(p->mem[other].vs_parent)) {
                membrane_free(&p->mem[other]);
                p->mem[other] = membrane_make(p->chart, p->ports, p->damped, p->averaged);
                memcpy(p->mem[other].sum, later, times(n, sizeof *later));
                project(p->mem[other].dir, later, n);
                p->mem[other].arrivals = m->recent;
                p->mem[other].spawned_at = p->clock;
                memset(later, 0, times(n, sizeof *later));
                m->recent = m->recent_power = 0;
                return;
            }
        }
        Ratio *copy_later = nought(n, sizeof *copy_later);
        memcpy(copy_later, later, times(n, sizeof *later));
        size_t rec = m->recent;
        memset(later, 0, times(n, sizeof *later));
        m->recent = m->recent_power = 0;
        (void)spawn_membrane(p, copy_later, rec);
        free(copy_later);
        return;
    }
    if (m->protect && !m->revisited) {
        /* A block routed to a locked membrane whose mean matches `early` votes for an authentic return. */
        witness(&m->returns, !m->run, m->run != 0);
        if (preserve(m->returns)) m->revisited = true, m->returns = (Evidence){0};
        memset(later, 0, times(n, sizeof *later));
        m->recent = m->recent_power = 0;
        return;
    }
    for (size_t i = 0; i < n; i++) {
        early[i] = joint(early[i], later[i]);
        later[i] = (Ratio){0};
    }
    m->past = plus(m->past, m->recent);
    m->past_power = plus(m->past_power, m->recent_power);
    m->recent = m->recent_power = 0;
}

size_t pool_step(MembranePool *p, const size_t *x, size_t world, PoolReading *reading, Ratio *scores_out) {
    if (p->sealed && (world != NONE || reading)) refuse("a sealed pool only answers");
    if (world != NONE && world >= p->ports) pool_grow(p, plus(world, 1));
    Chart c = p->chart;
    size_t n = times(c.times, c.channels);
    word *v = nought(c.width, sizeof *v);
    transport_read(c, x, v);
    size_t idx = route_pool(p, v, n);
    bool use_child = pool_uses_membrane(p, idx);
    Membrane *m = &p->mem[idx];
    bool locked = m->protect && !m->revisited;
    if (world != NONE && !p->stationary && !locked && !m->recent && !m->run) {
        copy_fit(&m->snap, use_child ? &m->fit : &p->parent);
        m->has_snap = true;
    }
    bool hold = world != NONE && !p->immediate;
    if (hold && starts_block(&p->parent)) {
        freeze_res(&p->parent);
        for (size_t i = 0; i < p->n_mem; i++) freeze_res(&p->mem[i].fit);
    }
    size_t first = NONE, second = NONE, one = NONE, two = NONE;
    Ratio *sp = scores_out && !use_child ? scores_out : NULL;
    Ratio *sc = scores_out && use_child ? scores_out : NULL;
    if (!p->sealed || !use_child) first = resolve_res(&p->parent, x, v, world, NULL, hold ? &one : NULL, sp);
    bool protect = m->protect && !m->revisited;
    if (!p->sealed || use_child) {
        if (world != NONE && !protect) m->fit.heard = plus(m->fit.heard, 1);
        second = resolve_res(&m->fit, x, v, protect ? NONE : world, NULL, hold ? &two : NULL, sc);
    }
    if (reading) *reading = (PoolReading){first, second, idx, resolution_choice(use_child ? &m->fit : &p->parent), use_child};
    if (world != NONE) {
        p->clock = plus(p->clock, 1);
        if (!hold) one = first, two = second;
        if (!protect) witness(&m->vs_parent, two == world, one == world);
        if (protect) {
            observe_membrane(p, idx, v, n);
            free(v);
            return use_child ? second : first;
        }
        m->arrivals = plus(m->arrivals, 1);
        for (size_t i = 0; i < n; i++) m->sum[i] = joint(m->sum[i], unpacked_way(v[i]));
        project(m->dir, m->sum, n);
        observe_membrane(p, idx, v, n);
    }
    free(v);
    return use_child ? second : first;
}

static void release_scales(Resolution *r, bool keep) {
    size_t choice = keep ? resolution_choice(r) : NONE;
    for (size_t i = 0; i < r->stages; i++) {
        free(r->scale[i].held);
        r->scale[i].held = NULL;
    }
    for (size_t i = 0; i < r->stages; i++)
        if (i != choice) {
            free(r->scale[i].w), r->scale[i].w = NULL;
            free(r->scale[i].avg), r->scale[i].avg = NULL;
            free(r->scale[i].last_t), r->scale[i].last_t = NULL;
        }
}

void pool_seal(MembranePool *p) {
    if (p->sealed) return;
    bool need_parent = false;
    for (size_t i = 0; i < p->n_mem; i++) {
        bool u = pool_uses_membrane(p, i);
        need_parent |= !u;
        release_scales(&p->mem[i].fit, u);
        resolution_free(&p->mem[i].snap);
        free(p->mem[i].sum), p->mem[i].sum = NULL;
        free(p->mem[i].moments), p->mem[i].moments = NULL;
    }
    release_scales(&p->parent, need_parent);
    p->sealed = true;
}

void pool_free(MembranePool *p) {
    resolution_free(&p->parent);
    for (size_t i = 0; i < p->n_mem; i++) membrane_free(&p->mem[i]);
    free(p->mem);
    *p = (MembranePool){0};
}

/* ---- AreaKnower: Holarchy Knower coupling Rings's discovered turn to MembranePool ---- */

void area_knower_init(AreaKnower *a, const Rings *rings, bool damped, bool averaged) {
    *a = (AreaKnower){.rings = rings, .damped = damped, .averaged = averaged};
}

void area_knower_free(AreaKnower *a) {
    if (a->active) pool_free(&a->pool);
    free(a->buf);
    free(a->sym_of);
    free(a->port_of);
    free(a->scores);
    *a = (AreaKnower){0};
}

static bool area_sync(AreaKnower *a) {
    const Rings *r = a->rings;
    if (!r || r->n_ring < ((size_t)1 << 1)) return false;
    size_t d = r->ring[0].period, t = r->ring[1].period;
    if (!d || !(t >> 1 >> 1)) return false;
    if (a->active && a->times == t && a->channels == d) return true;
    if (a->active) pool_free(&a->pool);
    a->times = t, a->channels = d;
    a->pool = pool_new(transport_chart(t, d), a->n_syms, a->damped, a->averaged);
    size_t need = times(t, d);
    a->buf = room_for(a->buf, &a->buf_cap, need, sizeof *a->buf);
    a->n_buf = 0, a->ready = false, a->active = true;
    return true;
}

static size_t area_ensure_sym(AreaKnower *a, size_t sym) {
    if (sym >= a->port_of_cap) {
        size_t ncap = room_past(plus(sym, 1));
        size_t *np = resized(a->port_of, ncap, sizeof *np);
        for (size_t i = a->port_of_cap; i < ncap; i++) np[i] = NONE;
        a->port_of = np, a->port_of_cap = ncap;
    }
    if (a->port_of[sym] == NONE) {
        size_t p = a->n_syms++;
        a->sym_of = room_for(a->sym_of, &a->sym_cap, a->n_syms, sizeof *a->sym_of);
        a->sym_of[p] = sym;
        a->port_of[sym] = p;
        if (a->active) pool_grow(&a->pool, a->n_syms);
        a->scores = room_for(a->scores, &a->scores_cap, a->n_syms, sizeof *a->scores);
    }
    return a->port_of[sym];
}

static void area_step_sym(AreaKnower *a, size_t sym, bool learn) {
    const Rings *r = a->rings;
    if (!r) return;
    bool is_pixel = sym - r->first < r->kinds;
    if (is_pixel) {
        if (!area_sync(a)) return;
        size_t turn = times(a->times, a->channels);
        if (!a->n_buf) a->ready = false;
        if (a->n_buf < turn) a->buf[a->n_buf++] = sym - r->first;
        if (a->n_buf == turn) {
            a->ready = true, a->scored = false;
            a->n_buf = 0;
        }
        return;
    }
    if (learn && a->ready && a->active) {
        size_t port = area_ensure_sym(a, sym);
        (void)pool_step(&a->pool, a->buf, port, NULL, NULL);
        a->turns_heard++;
    }
    a->n_buf = 0, a->ready = false, a->scored = false;
}

void area_knower_hear(AreaKnower *a, size_t sym) { area_step_sym(a, sym, true); }
static void area_heard(void *self, size_t sym) { area_step_sym(self, sym, true); }
static void area_heeded(void *self, size_t sym) { area_step_sym(self, sym, false); }
static void area_followed(void *self, size_t sym) { area_step_sym(self, sym, false); }
static void area_rested(void *self) { AreaKnower *a = self; a->n_buf = 0, a->ready = false, a->scored = false; }

/* Convert directed integer Ratio scores into a conserved margin-calibrated wave share
 * (summing to claimed <= 2^HOLD_FRACTION) for simplex_lend_share beside Rings.
 * When top margin is small, AreaKnower claims a small share and defers to Rings;
 * when top margin is large, AreaKnower claims a larger share cleanly. */
static bool area_says(void *self, size_t *tilt, size_t n_sym, size_t *state) {
    AreaKnower *a = self;
    if (!a->ready || !a->active || a->n_syms <= 1) return false;
    if (!a->scored) {
        a->scores = room_for(a->scores, &a->scores_cap, a->n_syms, sizeof *a->scores);
        (void)pool_step(&a->pool, a->buf, NONE, NULL, a->scores);
        a->scored = true, a->turns_named++;
    }
    size_t best = transport_best(a->scores, a->n_syms, NONE);
    if (best == NONE) return false;
    size_t second = transport_best(a->scores, a->n_syms, best);
    Ratio hi = a->scores[best];
    size_t margin = second != NONE ? joint(hi, reverse_way(a->scores[second])).up : CONTACT_ONE;
    size_t one = (size_t)1 << HOLD_FRACTION, half_c = CONTACT_ONE >> 1;
    size_t claimed = margin ? times(margin, one) / plus(margin, half_c) : 0;
    if (!claimed) return false;
    if (claimed > CONTACT_ONE) claimed = CONTACT_ONE;
    size_t step = CONTACT_ONE >> (1 << 1);
    if (!step) step = 1;
    for (size_t x = 0; x < n_sym; x++) tilt[x] = 0;
    size_t raw_sum = 0;
    for (size_t p = 0; p < a->n_syms; p++) {
        size_t sym = a->sym_of[p];
        if (sym >= n_sym) continue;
        size_t gap = joint(hi, reverse_way(a->scores[p])).up;
        size_t whole = gap / step, rem = gap % step, w = 0;
        if (whole < HOLD_FRACTION) {
            size_t base = one >> whole;
            w = base - times(base >> 1, rem) / step;
        }
        tilt[sym] = w, raw_sum = plus(raw_sum, w);
    }
    if (!raw_sum) return false;
    for (size_t p = 0; p < a->n_syms; p++) {
        size_t sym = a->sym_of[p];
        if (sym < n_sym && tilt[sym]) tilt[sym] = times(tilt[sym], claimed) / raw_sum;
    }
    *state = 1;
    return true;
}

Knower area_knower(AreaKnower *a) {
    return (Knower){a, area_heard, area_followed, area_rested, area_says, true, false, area_heeded, NULL, NULL, NULL, NULL, NULL, NULL};
}
