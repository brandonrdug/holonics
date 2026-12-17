#include "transport/transport.h"
#include <stdlib.h>
#include <string.h>

static size_t plus(size_t x, size_t y) { return hold_sum(x, y, "a path"); }
static size_t times(size_t x, size_t y) { return hold_product(x, y, "a path"); }
static size_t pairs(size_t n) { return n ? times(n, n - 1) >> 1 : 0; }

Passage passage_new(size_t n) {
    return (Passage){n, nought(n, sizeof(Ratio)), nought(pairs(n), sizeof(Ratio))};
}

void passage_free(Passage *p) {
    free(p->area);
    free(p->sum);
    *p = (Passage){0};
}

static void append(Passage *p, const Ratio *v, const Ratio *area) {
    for (size_t j = 0, k = 0; j < p->channels; j++) {
        for (size_t i = 0; i < j; i++, k++) {
            Ratio cross = joint(crossed(p->sum[i], v[j]), reverse_way(crossed(p->sum[j], v[i])));
            if (area) cross = joint(cross, area[k]);
            p->area[k] = joint(p->area[k], cross);
        }
    }
    for (size_t i = 0; i < p->channels; i++) p->sum[i] = joint(p->sum[i], v[i]);
}

void passage_add(Passage *p, const Ratio *step) { append(p, step, NULL); }
void passage_join(Passage *p, const Passage *next) {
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
static void project(word *out, const Ratio *x, size_t n) {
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
    project(out, v, n);
    out += n;
    size_t energy = 0;
    for (size_t k = 0; k < n; k++) {
        v[k] = opposed(plus(times(n, x[k]), total), plus(times(t, rows[k/d]), times(d, cols[k%d])));
        energy = plus(energy, crossed(v[k], v[k]).up);
    }
    free(rows);
    free(cols);
    project(out, v, n);
    out += n;

    /* At a leaf the clock is a channel of its own at the rms size of a difference. The
     * joins retain the cross terms even when both children's own areas are nought. */
    size_t leaves = (size_t)1 << (c.levels - 1), width = pairs(d + 1);
    Passage *path = nought(leaves, sizeof *path);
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
            Passage *p = path + j*stride;
            if (stride > 1) passage_join(p, p + (stride >> 1));
            memcpy(level + j*width, p->area, width * sizeof *level);
        }
        project(out + (k - 1)*width, level, k*width);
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
