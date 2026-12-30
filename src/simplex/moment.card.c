/* moment.card.c: a moment of hearing on the card, a lane a place (simplex_lay), plain C23 for both media. Every place reads the
 * medium as the moment began; their changes meet at its end in the places' order, as simplex_moment meets them on the cores: a
 * count added where an edge was, an edge made where none was (once, in the order of the first lane to ask), a face made for each
 * lane's division (its vertex numbered in the order of the first lane to ask), every count after, the tops found again, and each
 * wave moved on. What the level above lends a place meets its wave first, and its stretches meet it before the ground, as on the
 * cores. Unfolded, the ground in port order. */
#include "card/kernel.h"
#include "simplex/simplex.h"

#define ADD(p, v) __atomic_fetch_add((p), (v), __ATOMIC_RELAXED)
#define SUB(p, v) __atomic_fetch_sub((p), (v), __ATOMIC_RELAXED)
#define SWAP(p, v) __atomic_exchange_n((p), (v), __ATOMIC_RELAXED)
#define OR(p, v) __atomic_fetch_or((p), (v), __ATOMIC_RELAXED)
#define MAX(p, v) __atomic_fetch_max((p), (v), __ATOMIC_RELAXED)

#define V(v, f) vget(o, (v), (f))                  /* a vertex's field */
#define EP(e) eget(o, (e), X_PORT)                 /* an edge's port */
#define EC(e) eget(o, (e), X_COUNT)                /* and its count */
#define FC(f) at(o.fx)[f]                          /* the vertex a face leads to */
#define FP(f) V(FC(f), M_LAST)                     /* and so its port */
#define ONCE(d) at(o.tally)[(d) << 1]              /* a depth's edges holding one count */
#define TWICE(d) at(o.tally)[((d) << 1) + 1]       /* and two */

static size_t *at(size_t a) { return (size_t *)a; }

/* ---- records packed in their words: a field read, put, added to and swapped, each put an exchange of its word -------------- */

static bool may_be_none(size_t f) { return f == M_LAST || f == M_ASKED || f == M_FACES_ASKED; }

static size_t field_off(const Pack *p, size_t w, size_t f, bool none) {
    size_t x = (w >> p->shift[f]) & p->mask[f];
    return none && x == p->mask[f] ? NONE : x;
}

static size_t *vword(MomentOps o, size_t v, size_t f) { return at(o.vx) + v * o.vp.words + o.vp.at[f]; }
static size_t *eword(MomentOps o, size_t e, size_t f) { return at(o.ex) + e * o.ep.words + o.ep.at[f]; }
static size_t vget(MomentOps o, size_t v, size_t f) { return field_off(&o.vp, *vword(o, v, f), f, may_be_none(f)); }
static size_t eget(MomentOps o, size_t e, size_t f) { return field_off(&o.ep, *eword(o, e, f), f, false); }

static size_t field_on(const Pack *p, size_t w, size_t f, size_t x) { /* w with field f holding x */
    if (x == NONE) x = p->mask[f];
    else if (x >= p->mask[f]) CARD_STOP(); /* the field's places are laid wide enough before each moment */
    return (w & ~(p->mask[f] << p->shift[f])) | x << p->shift[f];
}

static size_t vswap(MomentOps o, size_t v, size_t f, size_t x) { /* field f of v holding x; what it held */
    size_t *w = vword(o, v, f), was = __atomic_load_n(w, __ATOMIC_RELAXED);
    while (!__atomic_compare_exchange_n(w, &was, field_on(&o.vp, was, f, x), false, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {}
    return field_off(&o.vp, was, f, may_be_none(f));
}

static void vput(MomentOps o, size_t v, size_t f, size_t x) { (void)vswap(o, v, f, x); }

static size_t vadd(MomentOps o, size_t v, size_t f, size_t d) { /* d more in field f of v; what it held */
    size_t was = (ADD(vword(o, v, f), d << o.vp.shift[f]) >> o.vp.shift[f]) & o.vp.mask[f];
    if (was + d >= o.vp.mask[f]) CARD_STOP();
    return was;
}

static size_t eadd(MomentOps o, size_t e, size_t f, size_t d) {
    size_t was = (ADD(eword(o, e, f), d << o.ep.shift[f]) >> o.ep.shift[f]) & o.ep.mask[f];
    if (was + d >= o.ep.mask[f]) CARD_STOP();
    return was;
}

static void eput(MomentOps o, size_t e, size_t port, size_t count) { /* an edge its lane owns, laid whole */
    size_t *r = at(o.ex) + e * o.ep.words;
    for (size_t k = 0; k < o.ep.words; k++) r[k] = 0;
    r[o.ep.at[X_PORT]] = field_on(&o.ep, r[o.ep.at[X_PORT]], X_PORT, port);
    r[o.ep.at[X_COUNT]] = field_on(&o.ep, r[o.ep.at[X_COUNT]], X_COUNT, count);
    r[o.ep.at[X_EPOCH]] = field_on(&o.ep, r[o.ep.at[X_EPOCH]], X_EPOCH, o.epoch);
}

static void eset(MomentOps o, size_t e, size_t f, size_t x) { /* field f of an edge its lane owns holding x */
    size_t *w = eword(o, e, f);
    *w = field_on(&o.ep, *w, f, x);
}

static void ecopy(MomentOps o, size_t to, size_t from) {
    for (size_t k = 0; k < o.ep.words; k++) at(o.ex)[to * o.ep.words + k] = at(o.ex)[from * o.ep.words + k];
}

static size_t plus(size_t a, size_t b) {
    size_t z;
    if (ckd_add(&z, a, b)) CARD_STOP();
    return z;
}

static size_t times(size_t a, size_t b) {
    size_t z;
    if (ckd_mul(&z, a, b)) CARD_STOP();
    return z;
}

static size_t places_of(size_t n) {
    size_t w = 0;
    while (n) n >>= 1, w++;
    return w;
}

static size_t room_of(size_t need) { /* the least of 1, 2, 3, 5, 8, ... at or above need */
    size_t a = 0, b = 1;
    while (b < need) {
        size_t c = plus(a, b);
        a = b, b = c;
    }
    return b;
}

static size_t room_held(size_t len) { return len ? room_of(len) : 0; }

static size_t room_class(size_t room) { /* which of 1, 2, 3, 5, 8, ... it is */
    size_t a = 0, b = 1, c = 0;
    for (; b < room; c++) {
        size_t d = plus(a, b);
        a = b, b = d;
    }
    return c;
}

static size_t *free_head(MomentOps o, bool faces, size_t room, size_t lane) { /* a room's lists, as many as a word's places
                                                                                * halved, a lane taking from and letting go into one */
    return at(o.free) + (((faces ? SPAN_PLACES << 1 : 0) + room_class(room)) * (SPAN_PLACES >> 1) + lane % (SPAN_PLACES >> 1));
}

/* Room for a run: one let go of the same room if there is one (no run is let go while rooms are taken), else fresh room at the
 * pool's end. A free room's first port is the next free room of its size. */
static size_t room_taken(MomentOps o, bool faces, size_t room, size_t lane) {
    size_t *head = free_head(o, faces, room, lane), h = __atomic_load_n(head, __ATOMIC_RELAXED);
    while (h != NONE)
        if (__atomic_compare_exchange_n(head, &h, faces ? FC(h) : at(o.ex)[h * o.ep.words], false, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) return h;
    return ADD(&at(o.lists)[faces ? L_USED_F : L_USED_E], room);
}

static void room_let_go(MomentOps o, bool faces, size_t off, size_t room) { /* kept, to be freed once no room is being taken */
    size_t *f = at(o.freed) + times(ADD(&at(o.lists)[L_FREED], 1), 1 + 1 + 1);
    f[0] = off, f[1] = room, f[1 + 1] = faces;
}

/* The lists of vertices asked for edges, asked for faces and counted, one after another. */
static size_t asked(MomentOps o) { return times(o.places, o.cap + 1 + 1); }
static size_t *etouch(MomentOps o) { return at(o.touched); }
static size_t *ftouch(MomentOps o) { return at(o.touched) + asked(o); }
static size_t *counted_v(MomentOps o) { return at(o.touched) + asked(o) + o.places; }

static bool deeper(MomentOps o, size_t a, size_t b) {
    size_t da = V(a, M_DEPTH), db = V(b, M_DEPTH);
    return da != db ? da > db : a < b;
}

static bool shallower(MomentOps o, size_t a, size_t b) {
    size_t da = V(a, M_DEPTH), db = V(b, M_DEPTH);
    return da != db ? da < db : a < b;
}

static size_t tube_index(MomentOps o, size_t v) { /* v's class's tube in the table */
    size_t pn = places_of(V(v, M_N)), pt = places_of(EC(V(v, M_EDGES) + V(v, M_TOP))), pd = places_of(V(v, M_DEPTH));
    size_t el = V(v, M_EDGE_LEN), t = o.unified ? places_of(el) : el;
    if (pn >= o.tube_p || pt >= o.tube_p || pd >= o.tube_d) CARD_STOP();
    const size_t *row = at(o.tube_row) + (((pd * o.tube_p + pt) * o.tube_p + pn) << 1);
    if (t >= row[1]) CARD_STOP();
    return row[0] + t;
}

static bool share_of(MomentOps o, size_t v, Deal *d, size_t *whole) { /* what v deals but for the wave: held over whole of it */
    const size_t *tb = at(o.tube) + (tube_index(o, v) << 1);
    size_t n = V(v, M_N), len = V(v, M_EDGE_LEN), dep = V(v, M_DEPTH);
    size_t den = plus(ONCE(dep), TWICE(dep) << 1), disc = ONCE(dep), shift = 0;
    if (!disc) den = 1, disc = 1; /* none holding one count: one count held back */
    size_t total = times(n, den) - times(disc, len);
    if (!total) return false;
    size_t all = times(n, den);
    while ((all >> shift) >> (SPAN_PLACES >> 1)) shift++;
    size_t K = (size_t)1 << (SPAN_PLACES >> 1 >> 1), first = times(K, total >> shift) / (all >> shift);
    size_t hc = plus(tb[0], first), ht = plus(plus(tb[0], tb[1]), K), hs = 0;
    while ((ht >> hs) >> (SPAN_PLACES >> 1)) hs++;
    *d = (Deal){.held = hc >> hs, .den = den, .disc = disc, .total = total}, *whole = ht >> hs;
    while ((total >> d->shift) >> (SPAN_PLACES >> 1)) d->shift++;
    return true;
}

static size_t dealt(Deal d, size_t run) { return times(d.held, run >> d.shift) / (d.total >> d.shift); }
static size_t owed(Deal d, size_t c) { return times(c, d.den) - d.disc; }

/* ---- what the level above lends a place for the moment ------------------------------------------------------------------- */

static size_t *lent_of(MomentOps o, size_t i) { return o.n_lent ? at(o.lent) + at(o.lent_off)[i] * J_WORDS : NULL; } /* lane i's
                                                                                                                  * first */
static size_t lents(MomentOps o, size_t i) { return o.n_lent ? at(o.lent_n)[i] : 0; }

static size_t *lent_cell(MomentOps o, const size_t *l) { /* its tube, by the places of its mass */
    size_t c = places_of(l[J_TOTAL]);
    if (l[J_TUBE] >= o.lent_room) CARD_STOP();
    return at(o.lent_tube) + ((l[J_TUBE] * (SPAN_PLACES + 1) + (c < SPAN_PLACES ? c : SPAN_PLACES)) << 1);
}

static size_t lent_find(MomentOps o, const size_t *l, size_t p) { /* the first of its ports not below p */
    const size_t *port = at(o.lent_w) + l[J_OFF];
    size_t lo = 0, hi = l[J_LEN];
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (port[mid] < p) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

static size_t lent_share(MomentOps o, const size_t *l, size_t p) {
    if (!l[J_HELD]) return 0;
    const size_t *port = at(o.lent_w) + l[J_OFF], *before = port + l[J_LEN];
    size_t k = lent_find(o, l, p);
    if (k == l[J_LEN] || port[k] != p) return 0;
    Deal d = {l[J_HELD], 1, 0, l[J_TOTAL], l[J_SHIFT]};
    return dealt(d, before[k + 1]) - dealt(d, before[k]);
}

/* A lent junction takes of the wave what its tube holds, before the contexts; its part of y's arc's start and its share of y. */
static void lent_meet(MomentOps o, size_t *l, size_t *wave, size_t y) {
    size_t K = (size_t)1 << (SPAN_PLACES >> 1 >> 1), t = l[J_TOTAL];
    l[J_HELD] = l[J_Y] = l[J_LO] = l[J_SHIFT] = 0;
    if (!t || !*wave) return;
    const size_t *tb = lent_cell(o, l);
    size_t all = plus(t, l[J_LEN]), sh = 0, as = 0;
    while ((t >> sh) >> (SPAN_PLACES >> 1)) sh++;
    while ((all >> as) >> (SPAN_PLACES >> 1)) as++;
    size_t first = l[J_CLAIMS] ? (t < K ? t : K) : times(K, t >> as) / (all >> as); /* a share holds what its masses claim */
    size_t hc = plus(tb[0], first), ht = plus(plus(tb[0], tb[1]), K), hs = 0;
    while ((ht >> hs) >> (SPAN_PLACES >> 1)) hs++;
    l[J_HELD] = times(*wave, hc >> hs) / (ht >> hs), l[J_SHIFT] = sh;
    *wave -= l[J_HELD];
    Deal d = {l[J_HELD], 1, 0, t, sh};
    l[J_LO] = dealt(d, (at(o.lent_w) + l[J_OFF] + l[J_LEN])[lent_find(o, l, y)]), l[J_Y] = lent_share(o, l, y);
}

/* ---- what the knowers tell a place: a lent junction each, formed on the card from the place's flow --------------------------- */

static size_t told_count(MomentOps o, size_t i) { return o.most_told ? at(o.told_n)[i] : 0; } /* lane i's junctions told */
static size_t *told_rec(MomentOps o, size_t i, size_t r) { return at(o.told_rec) + (i * o.most_told + r) * J_WORDS; }
static size_t *told_then(MomentOps o, size_t i, size_t r) { return at(o.told_then) + (i * o.most_told + r) * o.most_told; }
static size_t *told_flowed(MomentOps o, size_t i, size_t r) { return at(o.told_flowed) + i * o.most_told + r; }

static size_t lent_share_at(MomentOps o, const size_t *l, size_t held, size_t p) { /* its share of port p were it holding `held` */
    const size_t *port = at(o.lent_w) + l[J_OFF], *before = port + l[J_LEN];
    size_t k = held ? lent_find(o, l, p) : l[J_LEN], sh = 0;
    if (k == l[J_LEN] || port[k] != p) return 0;
    while ((l[J_TOTAL] >> sh) >> (SPAN_PLACES >> 1)) sh++;
    Deal d = {held, 1, 0, l[J_TOTAL], sh};
    return dealt(d, before[k + 1]) - dealt(d, before[k]);
}

/* ---- a place's stretches: the last `span` ports it heard, its ports in order with their counts ------------------------------ */

static size_t str_span(MomentOps o, size_t k) { return at(o.str)[(k << 1) + 1]; }

static size_t *str_of(MomentOps o, size_t k, size_t pl) { /* stretch k of place pl */
    size_t span = str_span(o, k);
    return at(at(o.str)[k << 1]) + pl * (R_HEAD + (span << 1 << 1) + 1);
}

static size_t *str_lane(MomentOps o, size_t i, size_t k) { return at(o.str_lane) + (i * o.n_str + k) * T_WORDS; }

static size_t str_find(const size_t *port, size_t len, size_t p) { /* the first of its ports not below p */
    size_t lo = 0, hi = len;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (port[mid] < p) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

/* Its share of port p this moment, off the counts before p and p's own. */
static size_t str_share(MomentOps o, size_t i, size_t k, size_t pl, size_t p) {
    const size_t *t = str_lane(o, i, k), *r = str_of(o, k, pl), span = str_span(o, k);
    if (!t[T_HELD]) return 0;
    const size_t *port = r + R_HEAD + span, *count = port + span, *before = count + span;
    size_t j = str_find(port, r[R_TYPES], p);
    if (j == r[R_TYPES] || port[j] != p) return 0;
    Deal d = {t[T_HELD], t[T_DEN], t[T_DISC], t[T_TOTAL], t[T_SHIFT]};
    size_t lo = times(d.den, before[j]) - times(d.disc, j);
    return dealt(d, lo + owed(d, count[j])) - dealt(d, lo);
}

/* A stretch takes of the wave what its tube holds, after the contexts and before the ground, dealing as a vertex does; its part of
 * y's arc's start and its share of y. */
static void str_meet(MomentOps o, size_t i, size_t k, size_t pl, size_t *wave, size_t y) {
    size_t *t = str_lane(o, i, k), *r = str_of(o, k, pl), span = str_span(o, k), n = r[R_N];
    for (size_t w = 0; w < T_WORDS; w++) t[w] = 0;
    if (!n || !*wave) return;
    size_t den = r[R_ONCE] + (r[R_TWICE] << 1), disc = r[R_ONCE];
    if (!disc) den = 1, disc = 1; /* none holding one count: one count held back */
    size_t total = times(n, den) - times(disc, r[R_TYPES]), all = times(n, den), as = 0, sh = 0, hs = 0;
    if (!total) return;
    while ((all >> as) >> (SPAN_PLACES >> 1)) as++;
    while ((total >> sh) >> (SPAN_PLACES >> 1)) sh++;
    const size_t *tb = at(o.str_tube) + (k << 1);
    size_t K = (size_t)1 << (SPAN_PLACES >> 1 >> 1), first = times(K, total >> as) / (all >> as);
    size_t hc = plus(tb[0], first), ht = plus(plus(tb[0], tb[1]), K);
    while ((ht >> hs) >> (SPAN_PLACES >> 1)) hs++;
    t[T_HELD] = times(*wave, hc >> hs) / (ht >> hs), t[T_SHIFT] = sh, t[T_TOTAL] = total, t[T_DEN] = den, t[T_DISC] = disc;
    if (!t[T_HELD]) return;
    *wave -= t[T_HELD];
    const size_t *port = r + R_HEAD + span, *before = port + span + span;
    size_t j = str_find(port, r[R_TYPES], y);
    t[T_LO] = dealt((Deal){t[T_HELD], den, disc, total, sh}, times(den, before[j]) - times(disc, j));
    t[T_Y] = str_share(o, i, k, pl, y);
}

/* Port p entering a stretch, or leaving it: its count, the tallies of ports held once and twice, and the counts before each port
 * from p's on. */
static void str_count(size_t *r, size_t span, size_t p, bool in) {
    size_t *port = r + R_HEAD + span, *count = port + span, *before = count + span, len = r[R_TYPES], j = str_find(port, len, p);
    size_t c = j < len && port[j] == p ? count[j] : 0;
    if (c == 1) r[R_ONCE]--;
    else if (c == 1 + 1) r[R_TWICE]--;
    if (in && !c) {
        for (size_t m = len; m > j; m--) port[m] = port[m - 1], count[m] = count[m - 1];
        port[j] = p, count[j] = 0, len++;
    }
    c = in ? c + 1 : c - 1, count[j] = c;
    if (!c) {
        for (size_t m = j; m + 1 < len; m++) port[m] = port[m + 1], count[m] = count[m + 1];
        len--;
    }
    if (c == 1) r[R_ONCE]++;
    else if (c == 1 + 1) r[R_TWICE]++;
    r[R_TYPES] = len, before[0] = 0;
    for (size_t m = j; m < len; m++) before[m + 1] = before[m] + count[m];
}

static size_t ground_before(MomentOps o, size_t j) {
    size_t r = 0;
    for (; j; j &= j - 1) r = plus(r, at(o.gsums)[j - 1]);
    return r;
}

static size_t ground_run(MomentOps o, Deal d, size_t j) { return times(d.den, ground_before(o, j)) - times(d.disc, j); }

static size_t ground_share(MomentOps o, Deal d, size_t p) {
    if (p >= V(o.ground, M_EDGE_LEN)) return 0;
    size_t lo = ground_run(o, d, p);
    return dealt(d, lo + owed(d, EC(V(o.ground, M_EDGES) + p))) - dealt(d, lo);
}

static size_t edge_at(MomentOps o, size_t v, size_t port) { /* where port stands among v's edges in order, by halving */
    size_t off = V(v, M_EDGES), lo = 0, hi = V(v, M_SORTED);
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (EP(off + mid) < port) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

static size_t edge_find(MomentOps o, size_t v, size_t port) { /* v's edge to port, or NONE: in order by halving, the tail whole */
    size_t off = V(v, M_EDGES), len = V(v, M_EDGE_LEN), sorted = V(v, M_SORTED);
    if (v == o.ground) return port < len ? off + port : NONE;
    size_t j = edge_at(o, v, port);
    if (j < sorted && EP(off + j) == port) return off + j;
    for (size_t e = off + sorted; e < off + len; e++)
        if (EP(e) == port) return e;
    return NONE;
}

/* A junction's counts on its edges in order before j, read off their running sums (each edge j - 1 holds the counts of the lowest
 * set binary place of j's edges ending at it). */
static size_t edge_before(MomentOps o, size_t v, size_t j) {
    size_t off = V(v, M_EDGES), r = 0;
    for (; j; j &= j - 1) r = plus(r, eget(o, off + j - 1, X_SUM));
    return r;
}

/* What a junction deals before port p, in its ports' order (its discounted counts on the ports below p), and its edge to p or NONE. */
static size_t edge_look(MomentOps o, Deal d, size_t v, size_t p, size_t *e) {
    size_t off = V(v, M_EDGES), len = V(v, M_EDGE_LEN), sorted = V(v, M_SORTED), j = edge_at(o, v, p), counts = edge_before(o, v, j), n = j;
    *e = j < sorted && EP(off + j) == p ? off + j : NONE;
    for (size_t t = off + sorted; t < off + len; t++) {
        size_t q = EP(t);
        if (q < p) counts = plus(counts, EC(t)), n++;
        else if (q == p) *e = t;
    }
    return times(d.den, counts) - times(d.disc, n);
}

static size_t edge_share(MomentOps o, Deal d, size_t v, size_t p) { /* its share of port p */
    if (!d.held || !d.total) return 0;
    size_t e, lo = edge_look(o, d, v, p, &e);
    return e == NONE ? 0 : dealt(d, lo + owed(d, EC(e))) - dealt(d, lo);
}

static size_t child_of(MomentOps o, size_t cu0, size_t cu1) { /* the vertex face (cu0, cu1) leads to, found by halving */
    size_t port = V(cu1, M_LAST), lo = 0, len = V(cu0, M_FACE_LEN), hi = len, off = V(cu0, M_FACES);
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (FP(off + mid) < port) lo = mid + 1;
        else hi = mid;
    }
    return lo < len && FP(off + lo) == port ? FC(off + lo) : NONE;
}

static bool is_port(MomentOps o, size_t v) {
    size_t p = V(v, M_LAST);
    return v != o.ground && p != NONE && p < o.ports && at(o.port_v)[p] == v;
}

static void born(MomentOps o, size_t v, size_t depth, size_t last) { /* a vertex in fresh room */
    vput(o, v, M_DEPTH, depth), vput(o, v, M_LAST, last);
    MAX(&at(o.lists)[L_DEEPEST], depth);
}

static size_t y_of(MomentOps o, size_t i) { /* the port lane i hears */
    if (!o.y_packed) return at(o.y)[i];
    return at(o.y)[i] & (((size_t)1 << ((SPAN_PLACES >> 1) - 1)) - 1);
}

static size_t place_of(MomentOps o, size_t i) { /* the place lane i hears for */
    if (!o.y_packed) return at(o.y)[o.places + i];
    return at(o.y)[i] >> (SPAN_PLACES >> 1);
}

static bool skip_of(MomentOps o, size_t i) { /* locked-contour face-birth suppression bit */
    return o.y_packed && ((at(o.y)[i] >> ((SPAN_PLACES >> 1) - 1)) & 1);
}

/* Fresh room for vertices, from `from` on: nothing asked of them. */
KERNEL simplex_moment_fresh(MomentOps o) {
    size_t v = o.from + thread_index();
    if (v >= o.to) return;
    for (size_t k = 0; k < o.vp.words; k++) at(o.vx)[v * o.vp.words + k] = 0;
    at(o.epochs)[v << 1] = NONE, at(o.epochs)[(v << 1) + 1] = 0;
    vput(o, v, M_ASKED, NONE), vput(o, v, M_FACES_ASKED, NONE);
}

static Deal *deal_at(MomentOps o, size_t b) { return (Deal *)at(o.deal) + b; }


/* Lane i's telling of this round (told_round), where it has one: the flow over every port as its place's wave stands, with what is
 * told before it met first (the last told first) and what is lent after, as simplex_flow lays it out; then its junction, each
 * port's mass the flow it is given and one more times its tilt above the least, its ports in order with their running masses;
 * what each junction told before it holds now; and the world's symbol's flow. None where no port has a mass. */
/* A telling's round in three: lane i walks the wave through its place's junctions in turn (those told before, those lent, then its
 * path, the stretches before the ground), keeping what each of the path's holds and what is left; a lane a (place, port) sums what
 * every junction gives the port and forms its mass from the tilt (a lane a place walking every port and every junction took 17.5
 * of the whole rung's 92 seconds of kernels, December 16); and lane i lays its told junction. Sums in any order: the same. */
static bool told_now(MomentOps o, size_t i) { return i < o.places && o.told_round < at(o.tell_n)[i]; }

KERNEL simplex_moment_told_meet(MomentOps o) {
    size_t i = thread_index();
    if (!told_now(o, i)) return;
    size_t pl = place_of(o, i), cap = o.cap, na = at(o.alen)[pl], y = y_of(o, i), nt = at(o.told_n)[i], wave = o.wave;
    size_t *chain = at(o.chain) + i * (cap + 1), *held = at(o.told_held) + i * (cap + 1);
    for (size_t r = nt; r-- > 0;) lent_meet(o, told_rec(o, i, r), &wave, y);
    for (size_t r = 0, *l = lent_of(o, i); r < lents(o, i); r++)
        if (!l[r * J_WORDS + J_ESCAPE]) lent_meet(o, l + r * J_WORDS, &wave, y);
    for (size_t k = 0; k <= na; k++) {
        size_t v = chain[k], whole;
        Deal d;
        if (k == na) {
            for (size_t s = 0; s < o.n_str; s++) str_meet(o, i, s, pl, &wave, y);
            for (size_t r = 0, *l = lent_of(o, i); r < lents(o, i); r++)
                if (l[r * J_WORDS + J_ESCAPE]) lent_meet(o, l + r * J_WORDS, &wave, y); /* stretches, then escape lents, before ground */
        }
        held[k] = 0;
        if (!V(v, M_N) || !wave || !share_of(o, v, &d, &whole)) continue;
        held[k] = times(wave, d.held) / whole, wave -= held[k];
    }
    at(o.told_left)[i] = wave;
    size_t single_flag = (size_t)1 << (SPAN_PLACES - 1);
    const size_t *tl = at(o.tell) + (at(o.tell_off)[i] + o.told_round) * TELL_WORDS;
    if (tl[TELL_ROW] & single_flag) {
        size_t np = o.np, half = SPAN_PLACES >> 1 >> 1, p = tl[TELL_ROW] & ~single_flag, over = tl[TELL_LEAST];
        size_t f = plus(np ? wave / np : 0, np && p < wave % np);
        for (size_t k = 0; k <= na; k++) {
            size_t v = chain[k], whole;
            Deal d;
            if (!held[k] || !share_of(o, v, &d, &whole)) continue;
            d.held = held[k], f = plus(f, edge_share(o, d, v, p));
        }
        for (size_t s = 0; s < o.n_str; s++) f = plus(f, str_share(o, i, s, pl, p));
        for (size_t r = 0; r < nt; r++) f = plus(f, lent_share(o, told_rec(o, i, r), p));
        for (size_t r = 0, *l = lent_of(o, i); r < lents(o, i); r++) f = plus(f, lent_share(o, l + r * J_WORDS, p));
        size_t mask = ((size_t)1 << half) - 1, tf = plus(f, 1);
        size_t m = plus(times(tf, over >> half), times(tf, over & mask) >> half);
        if (!m) return;
        size_t *rec = told_rec(o, i, nt), off = o.told_w + (i * o.most_told + nt) * ((np << 1) + 1);
        size_t *port = at(o.lent_w) + off, *run = port + 1;
        port[0] = p, run[0] = 0, run[1] = m;
        for (size_t w = 0; w < J_WORDS; w++) rec[w] = 0;
        rec[J_PLACE] = pl, rec[J_TUBE] = SIMPLEX_TOLD + tl[TELL_K], rec[J_LEN] = 1, rec[J_TOTAL] = m, rec[J_OFF] = off;
        for (size_t x = 0; x < nt; x++) told_then(o, i, nt)[x] = told_rec(o, i, x)[J_HELD];
        *told_flowed(o, i, nt) = p == y ? f : 0, at(o.told_n)[i] = nt + 1;
    }
}

KERNEL simplex_moment_told_flow(MomentOps o) {
    size_t np = o.np, lanes = times(o.places, np), half = SPAN_PLACES >> 1 >> 1, top = (size_t)1 << half << half;
    size_t single_flag = (size_t)1 << (SPAN_PLACES - 1);
    for (size_t t = thread_index(); t < lanes; t += thread_count()) {
        size_t i = t / np, p = t % np;
        if (!told_now(o, i)) continue;
        const size_t *tl = at(o.tell) + (at(o.tell_off)[i] + o.told_round) * TELL_WORDS;
        if (tl[TELL_ROW] & single_flag) continue;
        size_t pl = place_of(o, i), cap = o.cap, na = at(o.alen)[pl], nt = at(o.told_n)[i], wave = at(o.told_left)[i];
        const size_t *chain = at(o.chain) + i * (cap + 1), *held = at(o.told_held) + i * (cap + 1);
        size_t f = plus(np ? wave / np : 0, np && p < wave % np);
        for (size_t k = 0; k <= na; k++) {
            size_t v = chain[k], whole;
            Deal d;
            if (!held[k] || !share_of(o, v, &d, &whole)) continue;
            d.held = held[k], f = plus(f, edge_share(o, d, v, p));
        }
        for (size_t s = 0; s < o.n_str; s++) f = plus(f, str_share(o, i, s, pl, p));
        for (size_t r = 0; r < nt; r++) f = plus(f, lent_share(o, told_rec(o, i, r), p));
        for (size_t r = 0, *l = lent_of(o, i); r < lents(o, i); r++) f = plus(f, lent_share(o, l + r * J_WORDS, p));
        if (p == y_of(o, i)) at(o.told_y)[i] = f; /* the world's symbol's flow as it is told */
        const size_t *row = at(o.tell_rows) + tl[TELL_ROW] * np;
        size_t over = (row[p] < top ? row[p] : top) - tl[TELL_LEAST];
        size_t mask = ((size_t)1 << half) - 1, tf = plus(f, 1);
        at(o.told_flow)[i * np + p] = plus(times(tf, over >> half), times(tf, over & mask) >> half);
    }
}

KERNEL simplex_moment_told_rec(MomentOps o) {
    size_t i = thread_index();
    if (!told_now(o, i)) return;
    const size_t *tl = at(o.tell) + (at(o.tell_off)[i] + o.told_round) * TELL_WORDS;
    if (tl[TELL_ROW] & ((size_t)1 << (SPAN_PLACES - 1))) return;
    size_t pl = place_of(o, i), np = o.np, *flow = at(o.told_flow) + i * np, nt = at(o.told_n)[i], n = 0, y = y_of(o, i);
    for (size_t p = 0; p < np; p++) n += flow[p] != 0;
    if (!n) return;
    size_t *rec = told_rec(o, i, nt), off = o.told_w + (i * o.most_told + nt) * ((np << 1) + 1), *port = at(o.lent_w) + off, *run = port + n;
    for (size_t p = 0, q = 0, total = 0; p < np; p++)
        if (flow[p]) port[q] = p, run[q++] = total, total = plus(total, flow[p]), run[n] = total;
    for (size_t w = 0; w < J_WORDS; w++) rec[w] = 0;
    rec[J_PLACE] = pl, rec[J_TUBE] = SIMPLEX_TOLD + tl[TELL_K], rec[J_LEN] = n, rec[J_TOTAL] = run[n], rec[J_OFF] = off;
    for (size_t x = 0; x < nt; x++) told_then(o, i, nt)[x] = told_rec(o, i, x)[J_HELD];
    *told_flowed(o, i, nt) = y < np ? at(o.told_y)[i] : 0, at(o.told_n)[i] = nt + 1;
}

/* Lane i: its place's path's lanes, a junction each (its active vertices and the ground), laid end to end with the other places'
 * wherever they fall: a lane (i, k) of a path is then a lane of the moment, and no lane runs for room a place does not fill
 * (lanes for every place's room ran ten times as many as the paths hold). */
KERNEL simplex_moment_lanes(MomentOps o) {
    size_t i = thread_index();
    if (i >= o.places) return;
    if (o.n_lent) at(o.lent_off)[i] = 0, at(o.lent_n)[i] = 0;
    if (o.most_told) at(o.tell_off)[i] = 0, at(o.tell_n)[i] = 0, at(o.told_n)[i] = 0;
    size_t na = at(o.alen)[place_of(o, i)], first = ADD(&at(o.lists)[L_LANES], na + 1);
    at(o.lane_first)[i] = first;
    for (size_t k = 0; k <= na; k++) at(o.lane_at)[first + k] = i;
}

/* Lane r: unpack compact JIN_WORDS lent records and (lane, TELL_WORDS) tellings in one fused launch. */
KERNEL simplex_moment_unpack(MomentOps o) {
    size_t idx = thread_index();
    if (idx < o.n_lent) {
        size_t r = idx;
        size_t half = SPAN_PLACES >> 1, mask = ((size_t)1 << half) - 1;
        const size_t *in = at(o.lent_in) + r * JIN_WORDS;
        size_t pl_t = in[JIN_PL_TUBE], lane = pl_t & mask, tube = pl_t >> half;
        size_t lf = in[JIN_LEN_FL], len = lf & mask, fl = lf >> half;
        size_t off_in = in[JIN_OFF_IN], off_out = in[JIN_OFF_OUT];
        size_t *out = at(o.lent) + r * J_WORDS;
        for (size_t w = 0; w < J_WORDS; w++) out[w] = 0;
        out[J_PLACE] = place_of(o, lane), out[J_TUBE] = tube, out[J_LEN] = len;
        out[J_TOTAL] = in[JIN_TOTAL], out[J_OFF] = off_out;
        out[J_CLAIMS] = fl & 1, out[J_ESCAPE] = (fl >> 1) & 1;
        if (!r || (at(o.lent_in)[(r - 1) * JIN_WORDS + JIN_PL_TUBE] & mask) != lane) at(o.lent_off)[lane] = r;
        ADD(&at(o.lent_n)[lane], 1);
        const size_t *src = at(o.lent_win) + off_in;
        size_t *dp = at(o.lent_w) + off_out;
        if ((fl >> (1 + 1)) & 1) {
            size_t *dm = dp + len, run = 0;
            for (size_t k = 0; k < len; k++) {
                size_t pk = src[k];
                dp[k] = pk >> half, dm[k] = run, run = plus(run, pk & mask);
            }
            dm[len] = run;
        } else {
            size_t nw = (len << 1) + 1;
            for (size_t k = 0; k < nw; k++) dp[k] = src[k];
        }
        return;
    }
    size_t r = idx - o.n_lent;
    if (r >= o.n_tell) return;
    size_t step = TELL_WORDS + 1;
    const size_t *in = at(o.tell_in) + r * step;
    size_t lane = in[0];
    size_t *out = at(o.tell) + r * TELL_WORDS;
    for (size_t w = 0; w < TELL_WORDS; w++) out[w] = in[w + 1];
    if (!r || at(o.tell_in)[(r - 1) * step] != lane) at(o.tell_off)[lane] = r;
    ADD(&at(o.tell_n)[lane], 1);
}

static void lane_of(MomentOps o, size_t t, size_t *i, size_t *k) { /* lane t of the moment as (place lane, junction on its path) */
    *i = at(o.lane_at)[t], *k = t - at(o.lane_first)[*i];
}

/* Each of the moment's lanes of the places' paths, as many as the card counted (simplex_moment_lanes), a launch's lane striding
 * over them: the host need not read how many there are. */
#define EACH_PATH_LANE(o, i, k) for (size_t t_ = thread_index(), n_ = at((o).lists)[L_LANES], i, k; t_ < n_ && (lane_of((o), t_, &i, &k), true); t_ += thread_count())

/* Lane (i, k): the k-th of a place's active vertices (the ground last) on its path after as many as are deeper (depth, then the
 * lesser vertex, orders them wholly), and what it deals there but for the wave the walk brings (the share's whole in chain_y). */
static void order_lane(MomentOps o, size_t i, size_t k) {
    size_t cap = o.cap;
    size_t pl = place_of(o, i), *act = at(o.act) + pl * cap, na = at(o.alen)[pl], r = k < na ? 0 : na, v = k < na ? act[k] : o.ground;
    if (k > na) return;
    for (size_t j = 0; k < na && j < na; j++) r += deeper(o, act[j], v);
    Deal *d = deal_at(o, i * (cap + 1) + r);
    at(o.chain)[i * (cap + 1) + r] = v, *d = (Deal){0};
    if (V(v, M_N)) (void)share_of(o, v, d, &at(o.chain_y)[i * (cap + 1) + r]);
}

KERNEL simplex_moment_order(MomentOps o) { EACH_PATH_LANE(o, i, k) order_lane(o, i, k); }

/* Lane i: its place's wave's path, the active vertices deepest first (the lesser first among equals) and then the ground, and how
 * each junction on it deals the wave that reaches it, read off the medium as the moment began; the ground's shares, in closed form. */
KERNEL simplex_moment_path(MomentOps o) {
    size_t i = thread_index(), fresh = o.ports - o.np;
    if (!i)
        for (size_t k = 0; k < L_DEEPEST; k++) at(o.lists)[k] = 0;
    if (i < fresh) /* the ports first heard, held by nothing yet */
        born(o, o.n_v - fresh + i, 1, o.np + i), at(o.port_v)[o.np + i] = o.n_v - fresh + i, at(o.port_held)[o.np + i] = 0;
    if (i >= o.places) return;
    size_t pl = place_of(o, i), cap = o.cap, na = at(o.alen)[pl], y = y_of(o, i), b = i * (cap + 1);
    size_t *chain = at(o.chain) + b; /* the path in order (simplex_moment_order) */
    size_t len = na + 1, wave = o.wave, *l = lent_of(o, i);
    for (size_t r = told_count(o, i); r-- > 0;) lent_meet(o, told_rec(o, i, r), &wave, y); /* what is told meets the wave first, */
    for (size_t r = 0; r < lents(o, i); r++)
        if (!l[r * J_WORDS + J_ESCAPE]) lent_meet(o, l + r * J_WORDS, &wave, y); /* then what is lent */
    at(o.chain_len)[i] = len;
    for (size_t k = 0; k < len; k++) {
        size_t v = chain[k], q = b + k;
        if (k + 1 == len) {
            for (size_t s = 0; s < o.n_str; s++) str_meet(o, i, s, pl, &wave, y);
            for (size_t r = 0; r < lents(o, i); r++)
                if (l[r * J_WORDS + J_ESCAPE]) lent_meet(o, l + r * J_WORDS, &wave, y); /* stretches, then escape lents, before ground */
        }
        Deal *d = deal_at(o, q);
        size_t whole = at(o.chain_y)[q], e = NONE, off = V(v, M_EDGES); /* laid there with its share (simplex_moment_order) */
        bool active = V(v, M_N) && wave && d->total;
        size_t lo = v == o.ground ? 0 : (active ? edge_look(o, *d, v, y, &e) : (e = edge_find(o, v, y), 0));
        size_t has_cin = (size_t)1 << (SPAN_PLACES - 1);
        at(o.chain_y)[q] = 0, at(o.part)[q] = 0, at(o.has)[q] = (e != NONE ? e + 1 : 0) | (wave ? has_cin : 0), at(o.tops)[q] = NONE;
        if (V(v, M_N)) at(o.tops)[q] = EP(off + V(v, M_TOP));
        if (!active) { /* its share read before (simplex_moment_order) */
            *d = (Deal){0};
            continue;
        }
        d->held = times(wave, d->held) / whole, wave -= d->held;
        if (!d->held) continue;
        if (v == o.ground) {
            size_t gl = V(v, M_EDGE_LEN);
            at(o.part)[q] = dealt(*d, ground_run(o, *d, y < gl ? y : gl)), at(o.chain_y)[q] = ground_share(o, *d, y);
            continue;
        }
        at(o.part)[q] = dealt(*d, lo);
        if (e != NONE) at(o.chain_y)[q] = dealt(*d, lo + owed(*d, EC(e))) - dealt(*d, lo);
    }
    at(o.left)[i] = wave;
}

/* Lane (i, k): the flow given the top of the k-th context on lane i's path: dealt along it, the ground's, each stretch's, each lent's
 * and each told's, in that order, in place of what the path dealt it. Duplicate top ports skip recomputation bit-exactly. */
static void flows_lane(MomentOps o, size_t i, size_t k) {
    size_t cap = o.cap;
    size_t b = i * (cap + 1), len = at(o.chain_len)[i], p = k < len ? at(o.tops)[b + k] : NONE;
    if (p == NONE) return;
    for (size_t j = 0; j < k; j++)
        if (at(o.tops)[b + j] == p) { at(o.topflow)[b + k] = 0; return; }
    size_t pl = place_of(o, i), np = o.np, wave = at(o.left)[i], base = np ? wave / np : 0, rest = np ? wave % np : 0;
    size_t *l = lent_of(o, i), nl = lents(o, i), nt = told_count(o, i);
    Deal g = *deal_at(o, b + len - 1);
    size_t f = plus(base + (p < rest ? 1 : 0), g.total ? ground_share(o, g, p) : 0);
    for (size_t m = 0; m + 1 < len; m++) f = plus(f, edge_share(o, *deal_at(o, b + m), at(o.chain)[b + m], p)); /* each junction's,
                                                                                                                 * by halving */
    for (size_t s = 0; s < o.n_str; s++) f = plus(f, str_share(o, i, s, pl, p));
    for (size_t r = 0; r < nl; r++) f = plus(f, lent_share(o, l + r * J_WORDS, p));
    for (size_t r = 0; r < nt; r++) f = plus(f, lent_share(o, told_rec(o, i, r), p));
    at(o.topflow)[b + k] = f;
}

KERNEL simplex_moment_flows(MomentOps o) { EACH_PATH_LANE(o, i, k) flows_lane(o, i, k); }

/* Lane i: what its place heard (the world's symbol's flow, where its arc starts, what it would have said and that one's flow), and
 * the changes it would make, kept: the tubes' credits, the contexts whose counts return, the context it divides. */
KERNEL simplex_moment_heard(MomentOps o) {
    size_t i = thread_index();
    if (i >= o.places) return;
    size_t pl = place_of(o, i), cap = o.cap, *act = at(o.act) + pl * cap, na = at(o.alen)[pl], np = o.np, y = y_of(o, i);
    size_t b = i * (cap + 1), len = at(o.chain_len)[i], *chain = at(o.chain) + b, *cy = at(o.chain_y) + b;
    size_t wave = at(o.left)[i], base = np ? wave / np : 0, rest = np ? wave % np : 0, lo = 0, fy = 0, best = NONE, most = 0;
    size_t *l = lent_of(o, i), nl = lents(o, i);
    for (size_t k = 0; k < len; k++) lo = plus(lo, at(o.part)[b + k]);
    size_t nt = told_count(o, i);
    for (size_t r = 0; r < nt; r++) lo = plus(lo, told_rec(o, i, r)[J_LO]);
    for (size_t r = 0; r < nl; r++) lo = plus(lo, l[r * J_WORDS + J_LO]);
    for (size_t s = 0; s < o.n_str; s++) lo = plus(lo, str_lane(o, i, s)[T_LO]);
    lo = plus(lo, plus(times(base, y), y < rest ? y : rest));
    if (y < np) {
        fy = base + (y < rest ? 1 : 0);
        for (size_t k = 0; k < len; k++) fy = plus(fy, cy[k]);
        for (size_t s = 0; s < o.n_str; s++) fy = plus(fy, str_lane(o, i, s)[T_Y]);
        for (size_t r = 0; r < nl; r++) fy = plus(fy, l[r * J_WORDS + J_Y]);
        for (size_t r = 0; r < nt; r++) fy = plus(fy, told_rec(o, i, r)[J_Y]);
    }
    for (size_t k = 0; k < len; k++) { /* each top's flow, summed on a lane of its own (simplex_moment_flows) */
        size_t p = at(o.tops)[b + k], f = at(o.topflow)[b + k];
        if (p != NONE && (best == NONE || f > most || (f == most && p < best))) best = p, most = f;
    }
    size_t half = SPAN_PLACES >> 1, best_mask = ((size_t)1 << (half - (1 + 1))) - 1;
    size_t fy_full = (size_t)1 << (SPAN_PLACES - (1 + 1)), most_full = (size_t)1 << (SPAN_PLACES - 1);
    if (best != NONE && best >= best_mask) CARD_STOP();
    size_t *h = at(o.heard) + i * H_WORDS;
    h[H_FLOW_LO] = (fy == o.wave ? 0 : fy) | ((fy ? lo : 0) << half);
    h[H_MOST_BEST] = (most == o.wave ? 0 : most) | ((best == NONE ? best_mask : best) << half) |
                     (fy == o.wave ? fy_full : 0) | (most == o.wave ? most_full : 0);
    size_t *cr = at(o.credit) + b * C_WORDS, nc = 0, before = 0, K = (size_t)1 << (SPAN_PLACES >> 1 >> 1);
    for (size_t x = nt; x-- > 0;) { /* the tubes' credits, what is told first. A junction told after another was told the flow with
                                     * the other's in it, so of what it gives the symbol the other's share of that flow is the
                                     * other's too: each is credited with what it gave and its part of what those told after it gave */
        size_t *u = told_rec(o, i, x), gave = fy && u[J_HELD] ? u[J_Y] : 0;
        for (size_t z = x + 1; fy && z < nt; z++) {
            const size_t *w = told_rec(o, i, z), *wp = at(o.lent_w) + w[J_OFF];
            size_t k = lent_find(o, w, y), was = k < w[J_LEN] && wp[k] == y ? *told_flowed(o, i, z) >> 1 : 0;
            if (was) gave = plus(gave, times(told_rec(o, i, z)[J_CARRIED], lent_share_at(o, u, told_then(o, i, z)[x], y) >> 1) / was);
        }
        u[J_CARRIED] = gave < fy ? gave : fy; /* what it gave, until its credit is laid below */
    }
    for (size_t x = nt; x-- > 0;) {
        size_t *u = told_rec(o, i, x), gave = u[J_CARRIED];
        if (!(u[J_CREDIT] = fy ? u[J_HELD] || gave : u[J_HELD] != 0)) continue;
        size_t qk = o.wave ? times(u[J_HELD], K) / o.wave : 0;
        if (!fy) { /* no flow for the world's symbol: debit by direct wave exposure */
            u[J_CARRIED] = 0, u[J_MISSED] = qk;
            continue;
        }
        size_t pk = times(gave, K) / fy, wk = qk > pk ? qk : pk;
        u[J_CARRIED] = times(wk, gave) / fy, u[J_MISSED] = times(wk, fy - gave) / fy, before = plus(before, u[J_HELD] ? u[J_Y] : 0);
    }
    for (size_t r = 0; r < nl; r++) { /* then what is lent before contexts */
        size_t *j = l + r * J_WORDS;
        if (j[J_ESCAPE]) continue;
        if (!(j[J_CREDIT] = fy && j[J_HELD])) continue;
        j[J_CARRIED] = times(j[J_Y], K) / fy, j[J_MISSED] = times(fy - before - j[J_Y], K) / fy, before = plus(before, j[J_Y]);
    }
    for (size_t k = 0; fy && k < len; k++) {
        size_t v = chain[k];
        if (k + 1 == len) {
            for (size_t s = 0; s < o.n_str; s++) { /* stretches credited before escape lents and ground */
                size_t *t = str_lane(o, i, s);
                if (!(t[T_CREDIT] = t[T_HELD] != 0)) continue;
                t[T_CARRIED] = times(t[T_Y], K) / fy, t[T_MISSED] = times(fy - before - t[T_Y], K) / fy, before = plus(before, t[T_Y]);
            }
            for (size_t r = 0; r < nl; r++) { /* escape lents credited after stretches, before ground */
                size_t *j = l + r * J_WORDS;
                if (!j[J_ESCAPE]) continue;
                if (!(j[J_CREDIT] = j[J_HELD] != 0)) continue;
                j[J_CARRIED] = times(j[J_Y], K) / fy, j[J_MISSED] = times(fy - before - j[J_Y], K) / fy, before = plus(before, j[J_Y]);
            }
        }
        size_t has_cin = (size_t)1 << (SPAN_PLACES - 1);
        if (!V(v, M_N) || !(at(o.has)[b + k] & has_cin)) continue;
        size_t *c = cr + nc++ * C_WORDS;
        c[C_TUBE] = tube_index(o, v), c[C_CARRIED] = times(cy[k], K) / fy, c[C_MISSED] = times(fy - before - cy[k], K) / fy;
        before = plus(before, cy[k]);
    }
    at(o.n_credit)[i] = nc;
    size_t *ct = at(o.counted) + b, nn = 0;
    for (size_t k = 0; k < len; k++) { /* the return: through the first context that has met y before */
        ct[nn++] = chain[k];
        if (k + 1 < len ? (at(o.has)[b + k] & (((size_t)1 << (SPAN_PLACES - 1)) - 1)) : edge_find(o, chain[k], y) != NONE) break;
    }
    at(o.n_counted)[i] = nn;
    size_t u1 = NONE, u0 = NONE, *pv = at(o.prev) + pl * cap, npv = at(o.plen)[pl];
    if (!skip_of(o, i) && !(o.unified && fy >= (o.wave >> 1))) {
        for (size_t k = 0; k < na; k++)
            if (is_port(o, act[k])) u1 = act[k];
        for (size_t k = 0; u1 != NONE && k < npv; k++) { /* the shallowest context of two moments ago not yet followed by u1 */
            size_t cu = pv[k];
            if (o.deep_most && V(cu, M_DEPTH) >= o.deep_most) continue;
            if (child_of(o, cu, u1) != NONE) continue;
            if (u0 == NONE || shallower(o, cu, u0)) u0 = cu;
        }
    }
    at(o.u0)[i] = u0, at(o.u1)[i] = u1, at(o.creator)[i] = 0;
}

static void touch(MomentOps o, size_t v) { /* v's counts changed: its tube's row is looked at again */
    counted_v(o)[ADD(&at(o.lists)[L_TOUCHED], 1)] = v; /* as often as it is counted */
}

static void count_one(MomentOps o, size_t v, size_t e) {
    size_t c = eadd(o, e, X_COUNT, 1), dep = V(v, M_DEPTH);
    if (c == 1) SUB(&ONCE(dep), 1);
    if (c == 1 + 1) SUB(&TWICE(dep), 1);
    if (c + 1 == 1) ADD(&ONCE(dep), 1);
    if (c + 1 == 1 + 1) ADD(&TWICE(dep), 1);
    (void)vadd(o, v, M_N, 1);
    if (v == o.ground)
        for (size_t j = e - V(v, M_EDGES) + 1, len = V(v, M_EDGE_LEN); j <= len; j += j & (~j + 1)) ADD(&at(o.gsums)[j - 1], 1);
    else /* and its running sums (laid again whole where the moment merges new edges in: simplex_moment_esums) */
        for (size_t j = e - V(v, M_EDGES) + 1, off = V(v, M_EDGES), sorted = V(v, M_SORTED); j <= sorted; j += j & (~j + 1))
            (void)eadd(o, off + j - 1, X_SUM, 1);
    touch(o, v);
}

static void ask_edge(MomentOps o, size_t v, size_t y, size_t i) { /* an edge v -> y asked for by lane i, listed at v */
    size_t r = ADD(&at(o.lists)[L_REQ], 1);
    at(o.rv)[r] = v, at(o.ry)[r] = y, at(o.rp)[r] = i;
    if ((at(o.next)[r] = vswap(o, v, M_ASKED, r)) == NONE) etouch(o)[ADD(&at(o.lists)[L_ETOUCH], 1)] = v;
}

/* Lane i's changes on what was there: the tubes' credits, a count on each edge that was, an edge asked for where none was, a face
 * asked for. */
KERNEL simplex_moment_count(MomentOps o) {
    size_t i = thread_index();
    if (i >= o.places) return;
    size_t y = y_of(o, i), cap = o.cap, *cr = at(o.credit) + i * (cap + 1) * C_WORDS, *ct = at(o.counted) + i * (cap + 1);
    for (size_t k = 0; k < at(o.n_credit)[i]; k++) {
        const size_t *c = cr + k * C_WORDS;
        ADD(&at(o.tube)[c[C_TUBE] << 1], c[C_CARRIED]), ADD(&at(o.tube)[(c[C_TUBE] << 1) + 1], c[C_MISSED]);
    }
    for (size_t r = 0, *l = lent_of(o, i); r < lents(o, i); r++, l += J_WORDS)
        if (l[J_CREDIT]) {
            size_t *tb = lent_cell(o, l);
            ADD(&tb[0], l[J_CARRIED]), ADD(&tb[1], l[J_MISSED]);
        }
    for (size_t r = 0; r < told_count(o, i); r++) {
        const size_t *l = told_rec(o, i, r);
        if (l[J_CREDIT]) {
            size_t *tb = lent_cell(o, l);
            ADD(&tb[0], l[J_CARRIED]), ADD(&tb[1], l[J_MISSED]);
        }
    }
    for (size_t s = 0; s < o.n_str; s++) {
        const size_t *t = str_lane(o, i, s);
        if (t[T_CREDIT]) ADD(&at(o.str_tube)[s << 1], t[T_CARRIED]), ADD(&at(o.str_tube)[(s << 1) + 1], t[T_MISSED]);
    }
    size_t *has = at(o.has) + i * (cap + 1);
    for (size_t k = 0; k < at(o.n_counted)[i]; k++) { /* the k-th returning is the path's k-th: its edge to y as the deal found it;
                                                       * kept for the tops as its place in the run, one on */
        size_t hk = has[k] & (((size_t)1 << (SPAN_PLACES - 1)) - 1);
        size_t v = ct[k], e = v == o.ground ? edge_find(o, v, y) : hk ? hk - 1 : NONE;
        if (e != NONE) count_one(o, v, e), has[k] = e - V(v, M_EDGES) + 1;
        else ask_edge(o, v, y, i), has[k] = 0;
    }
    size_t u0 = at(o.u0)[i];
    if (u0 != NONE && (at(o.fnext)[i] = vswap(o, u0, M_FACES_ASKED, i)) == NONE) ftouch(o)[ADD(&at(o.lists)[L_FTOUCH], 1)] = u0;
    if (o.n_str) {
        size_t pl = place_of(o, i);
        for (size_t k = 0; k < o.n_str; k++) {
            size_t span = str_span(o, k), *r = str_of(o, k, pl), *ring = r + R_HEAD;
            if (r[R_N] == span) {
                str_count(r, span, ring[r[R_AT]], false);
                ring[r[R_AT]] = y, r[R_AT] = r[R_AT] + 1 == span ? 0 : r[R_AT] + 1;
            } else ring[r[R_N]++] = y;
            str_count(r, span, y, true);
        }
    }
}

/* Lane i asking a vertex for a face makes it where no lane before it asked the same vertex for the face of the same port, and
 * notes its face's maker: a lane each, every lane reading its vertex's asks (where a vertex's lane read them all for each, the
 * ground asked by thousands of places held one lane for the rest of the moment). */
KERNEL simplex_moment_faces(MomentOps o) {
    size_t i = thread_index();
    if (i >= o.places || at(o.u0)[i] == NONE) return;
    size_t port = V(at(o.u1)[i], M_LAST), maker = i;
    for (size_t b = V(at(o.u0)[i], M_FACES_ASKED); b != NONE; b = at(o.fnext)[b])
        if (b < maker && V(at(o.u1)[b], M_LAST) == port) maker = b;
    at(o.creator)[i] = maker == i, at(o.vid)[i] = maker;
}

/* The makers numbered in the lanes' order, in blocks of `stride` lanes: each block's makers, */
KERNEL simplex_moment_blocks(MomentOps o) {
    size_t j = thread_index(), from = j * o.stride, r = 0;
    if (from >= o.places) return;
    for (size_t i = from; i < o.places && i < from + o.stride; i++) r += at(o.creator)[i];
    at(o.rank_to)[j] = r;
}

/* then each lane's number: the makers of the blocks before its own, and of its own up to it. */
KERNEL simplex_moment_rank(MomentOps o) {
    size_t i = thread_index();
    if (i >= o.places) return;
    size_t j = i / o.stride, r = 0;
    for (size_t k = 0; k < j; k++) r += at(o.rank_to)[k];
    for (size_t k = j * o.stride; k <= i; k++) r += at(o.creator)[k];
    at(o.rank)[i] = r;
}

/* Each lane that divides: its face's vertex (born by the lane that makes it), and the edge to its port asked for there. */
KERNEL simplex_moment_divide(MomentOps o) {
    size_t i = thread_index();
    if (i >= o.places || at(o.u0)[i] == NONE) return;
    if (at(o.creator)[i]) {
        size_t u0 = at(o.u0)[i], u1 = at(o.u1)[i], d0 = V(u0, M_DEPTH), d1 = V(u1, M_DEPTH);
        born(o, o.n_v + at(o.rank)[i] - 1, (d0 > d1 ? d0 : d1) + 1, V(u1, M_LAST));
        ADD(&at(o.lists)[L_BORN], 1), ADD(&at(o.port_held)[V(u1, M_LAST)], 1); /* a context ending in its port holds it */
        if (d0 == 1) ADD(&at(o.port_held)[V(u0, M_LAST)], 1); /* a depth-2 face starting at a port holds it */
    }
    size_t vd = o.n_v + at(o.rank)[at(o.vid)[i]] - 1;
    at(o.vid)[i] = vd;
    ask_edge(o, vd, y_of(o, i), i);
}

/* Lane r: an edge asked for, its lane let go (NONE) where an earlier lane asked the same port of the same vertex. A vertex's asks
 * are read by as many lanes as it has, where one lane read them all against each other (the whole rung's moments spent 33 of
 * their 115 seconds on the card so). The earliest ask of each port is never let go, so what another lane lets go meanwhile
 * changes no outcome. The ground's asks are its ports first heard, and none is let go. */
KERNEL simplex_moment_firsts(MomentOps o) {
    size_t r = thread_index();
    if (r >= at(o.lists)[L_REQ]) return;
    size_t v = at(o.rv)[r], y = at(o.ry)[r], p = __atomic_load_n(&at(o.rp)[r], __ATOMIC_RELAXED);
    if (p == NONE || v == o.ground) return;
    for (size_t b = V(v, M_ASKED); b != NONE; b = at(o.next)[b])
        if (at(o.ry)[b] == y && __atomic_load_n(&at(o.rp)[b], __ATOMIC_RELAXED) < p) {
            __atomic_store_n(&at(o.rp)[r], NONE, __ATOMIC_RELAXED);
            return;
        }
}

/* Lane u: a context of two symbols adds each of its faces' counts, and the count's square, to the pair (the port it ends in, the
 * face's port): the medium's backward spread read where it is laid (simplex_pairs_before), where bringing the medium back to the
 * cores and laying it again for each read took the binder's cut 2.6 of its 3.8 seconds on the 14.2 MB world. */
KERNEL simplex_moment_pairs(MomentOps o) {
    size_t u = thread_index();
    if (u >= o.n_v || V(u, M_DEPTH) != 1 + 1) return;
    size_t b = V(u, M_LAST), off = V(u, M_FACES), len = V(u, M_FACE_LEN);
    for (size_t i = 0; i < len; i++) {
        size_t v = FC(off + i), n = V(v, M_N), *p = at(o.pairs) + ((b * o.ports + V(v, M_LAST)) << 1);
        ADD(&p[0], n), ADD(&p[1], n * n);
    }
}

/* ---- letting go of the coldest leaves where the medium is laid (simplex_compact) ---------------------------------------------- */

KERNEL simplex_epochs_clear(MomentOps o) { /* lane v: vertex v crossed in no epoch yet */
    size_t v = thread_index();
    if (v < o.n_v) at(o.epochs)[v << 1] = NONE, at(o.epochs)[(v << 1) + 1] = 0;
}

/* A leaf's bin: fewest binary places of return persistence (epochs * eff_n, smooth multi-epoch weight across Stokes boundaries),
 * using inflection-bearing crossings (high half of epochs word) when inflect_bin is active so stationary background filler
 * never earns immortality over rare high-surprise domain or relational leaves. */
static size_t leaf_bin(MomentOps o, size_t v) {
    size_t half = SPAN_PLACES >> 1, lp = V(v, M_LAST);
    if ((o.cnone && at(o.cnone)[lp]) || at(o.cmark)[v] == 1) return 0; /* ending in or starting from a unit spelled by none below */
    size_t vn = V(v, M_N), el = V(v, M_EDGE_LEN), n_ports = o.ports, avg_ph = o.n_v / (n_ports ? n_ports : 1);
    size_t max_major = (SPAN_PLACES << 1) - 1, rar_cap = CHAR_BIT >> 1, half_b = (size_t)1 << half;
    size_t slope_q = 0, rarity = 0;
    if (el && vn > 1 && lp < n_ports) { /* Harder-Narasimhan slope mu = deg / rk (HarderNarasimhanFiltration.lean); singletons sit in major 0 */
        size_t vt = V(v, M_EDGES) + V(v, M_TOP), top_c = EC(vt), bv = at(o.port_v)[lp];
        size_t tc = top_c, dv = vn, gain = 1, rep = places_of(top_c + 1);
        while (tc >= half_b) tc >>= 1, dv >>= 1;
        size_t pure = dv ? (tc << CHAR_BIT) / dv : 0, rk = el + 1;
        if (rep > CHAR_BIT) rep = CHAR_BIT;
        if (bv < o.n_v && V(bv, M_EDGE_LEN)) {
            size_t bt_idx = V(bv, M_EDGES) + V(bv, M_TOP), bn = V(bv, M_N), bt = EC(bt_idx);
            if (EP(vt) != EP(bt_idx)) gain = 1 + places_of(bn / (bn > bt ? bn - bt : 1));
            else {
                size_t btc = bt, bdv = bn;
                while (btc >= half_b) btc >>= 1, bdv >>= 1;
                size_t bpure = bdv ? (btc << CHAR_BIT) / bdv : 0;
                /* Zero-recoil redundant leaf matching parent top port within 1/4 purity dissolves first. */
                if (pure <= bpure + (bpure >> (1 << 1)) && bpure <= pure + (pure >> (1 << 1))) gain = 0;
            }
        }
        slope_q = (pure * gain * rep) / rk;
    }
    size_t major = 0;
    if (slope_q) {
        if (lp < n_ports && at(o.port_held)[lp] < avg_ph) {
            size_t ph = at(o.port_held)[lp];
            rarity = places_of(avg_ph / (ph ? ph : 1));
            if (rarity > rar_cap) rarity = rar_cap;
        }
        major = places_of(slope_q) + rarity;
        if (major > max_major) major = max_major;
    }
    return major * (o.cdepth + 1) + (o.cdepth - V(v, M_DEPTH)) + 1;
}

/* Lane t: below the vertices, vertex t unmarked; below the places, every vertex of place t's wave, the one before and this one,
 * held (NONE). The marks are made first (simplex_compact_clear), then held (simplex_compact_hold). */
KERNEL simplex_compact_clear(MomentOps o) {
    size_t v = thread_index();
    if (v < o.n_v) at(o.cmark)[v] = 0;
}

KERNEL simplex_compact_hold(MomentOps o) {
    size_t p = thread_index();
    if (p >= o.places) return;
    const size_t *act = at(o.act) + p * o.cap, *prev = at(o.prev) + p * o.cap;
    for (size_t k = 0; k < at(o.alen)[p]; k++) at(o.cmark)[act[k]] = NONE;
    for (size_t k = 0; k < at(o.plen)[p]; k++) at(o.cmark)[prev[k]] = NONE;
}

/* Lane v: a vertex at depth cbin whose prefix begins with a unit spelled by none below marks its face children with 1
 * (preserving wave-held NONE) so dead-word subtrees empty out instead of stranding stale depth-2+ faces on recycled ports. */
KERNEL simplex_compact_dead(MomentOps o) {
    size_t v = thread_index();
    if (v >= o.n_v || V(v, M_DEPTH) != o.cbin) return;
    if (o.cbin == 1 ? !at(o.cnone)[V(v, M_LAST)] : at(o.cmark)[v] != 1) return;
    size_t off = V(v, M_FACES), len = V(v, M_FACE_LEN);
    for (size_t i = 0; i < len; i++) {
        size_t c = FC(off + i);
        if (at(o.cmark)[c] != NONE) at(o.cmark)[c] = 1;
    }
}

/* Lane v: a leaf (two symbols deep or more, no face, held by no wave) counted in its bin and marked with it and one; any other
 * vertex marked nought, kept. */
KERNEL simplex_compact_bins(MomentOps o) {
    size_t v = thread_index();
    if (v >= o.n_v) return;
    bool leaf = at(o.cmark)[v] != NONE && V(v, M_DEPTH) > 1 && !V(v, M_FACE_LEN);
    size_t bin = leaf ? leaf_bin(o, v) : 0;
    if (leaf) ADD(&at(o.cbins)[bin], 1);
    at(o.cmark)[v] = leaf ? bin + 1 : 0;
}

/* Lane v: a leaf of a bin up to cbin let go: its edges leave their depth's tallies and their run is free; marked nought, any other
 * one. */
KERNEL simplex_compact_gone(MomentOps o) {
    size_t v = thread_index();
    if (v >= o.n_v) return;
    size_t m = at(o.cmark)[v];
    if (!m || m - 1 > o.cbin) {
        at(o.cmark)[v] = 1;
        return;
    }
    size_t dep = V(v, M_DEPTH), e0 = V(v, M_EDGES), len = V(v, M_EDGE_LEN);
    for (size_t e = e0; e < e0 + len; e++) {
        size_t c = EC(e);
        if (c == 1) SUB(&ONCE(dep), 1);
        if (c == 1 + 1) SUB(&TWICE(dep), 1);
        SUB(&at(o.port_held)[EP(e)], 1); /* the ports its edges held, and its own last */
    }
    SUB(&at(o.port_held)[V(v, M_LAST)], 1);
    if (len) {
        size_t next = SWAP(free_head(o, false, room_held(len), v), e0);
        at(o.ex)[e0 * o.ep.words] = next;
    }
    ADD(&at(o.lists)[L_GONE_E], len), ADD(&at(o.lists)[L_GONE_V], 1);
    at(o.cmark)[v] = 0;
}

/* Lane v: a kept vertex of a medium whose symbols are units (Simplex.forgets): its edges still held once an epoch after they were
 * made let go, those it keeps closed up in their order, its top found again and its running sums laid again. Each lets go of
 * its port, so that the unit's number is named again once nothing holds it (on the 1 GB gate every port vertex kept an edge to
 * each unit that ever followed it, no number came free, and level 1's ports passed 13 million before the card ran out). */
KERNEL simplex_compact_edges(MomentOps o) {
    size_t v = thread_index();
    if (v >= o.n_v || v == o.ground || !at(o.cmark)[v]) return;
    size_t off = V(v, M_EDGES), len = V(v, M_EDGE_LEN), sorted = V(v, M_SORTED), dep = V(v, M_DEPTH), kept = 0, in_order = 0, gone = 0, counts = 0;
    bool dead = o.cnone && at(o.cnone)[V(v, M_LAST)]; /* a context ending in a unit spelled by none below: what follows it */
    for (size_t i = 0; i < len; i++) {
        size_t e = off + i, c = EC(e);
        if ((c == 1 && eget(o, e, X_EPOCH) < o.epoch) || dead || (o.cnone && at(o.cnone)[EP(e)])) { /* held once an epoch, or of a
                                                                                                    * unit spelled by none: let go */
            if (c == 1) SUB(&ONCE(dep), 1);
            if (c == 1 + 1) SUB(&TWICE(dep), 1);
            SUB(&at(o.port_held)[EP(e)], 1), gone++, counts += c;
            continue;
        }
        if (kept != i) ecopy(o, off + kept, e);
        in_order += i < sorted, kept++;
    }
    if (!gone) return;
    size_t top = 0;
    for (size_t j = 1; j < kept; j++)
        if (EC(off + j) > EC(off + top) || (EC(off + j) == EC(off + top) && EP(off + j) < EP(off + top))) top = j;
    vput(o, v, M_N, V(v, M_N) - counts), vput(o, v, M_EDGE_LEN, kept), vput(o, v, M_SORTED, in_order), vput(o, v, M_TOP, top);
    size_t pn = places_of(V(v, M_N)), pt = places_of(kept ? EC(off + top) : 0), pd = places_of(dep), w = (pd * o.tube_p + pt) * o.tube_p + pn;
    size_t kt = o.unified ? places_of(kept) : kept;
    if (kt >= at(o.tube_row)[(w << 1) + 1]) MAX(&at(o.tube_need)[w], kt + 1), OR(&at(o.lists)[L_GROW], 1); /* its class's row
                                                                                                          * long enough for it */
    for (size_t j = 0; j < in_order; j++) eset(o, off + j, X_SUM, EC(off + j));
    for (size_t j = 1; j <= in_order; j++) /* each node's sum into its parent's, the lowest first */
        if (j + (j & (~j + 1)) <= in_order) {
            size_t p = j + (j & (~j + 1)) - 1;
            eset(o, off + p, X_SUM, plus(eget(o, off + p, X_SUM), eget(o, off + j - 1, X_SUM)));
        }
    ADD(&at(o.lists)[L_GONE_E], gone);
}

/* Lane b: the vertices of run b counted kept, into cto's slot for the run (the host adds them up before simplex_compact_ids). */
KERNEL simplex_compact_runs(MomentOps o) {
    size_t b = thread_index(), from = b * o.cblock, n = 0;
    if (from >= o.n_v) return;
    for (size_t v = from; v < from + o.cblock && v < o.n_v; v++) n += at(o.cmark)[v];
    at(o.cbins)[b] = n;
}

/* Lane b: the vertices of run b numbered anew from the kept before them (cbins[b], summed by the host); NONE where let go. */
KERNEL simplex_compact_ids(MomentOps o) {
    size_t b = thread_index(), from = b * o.cblock, k = at(o.cbins)[b];
    if (from >= o.n_v) return;
    for (size_t v = from; v < from + o.cblock && v < o.n_v; v++) at(o.cto)[v] = at(o.cmark)[v] ? k++ : NONE;
}

/* Lane v: a kept vertex's faces leading to a leaf let go left out, the others' vertices numbered anew; its record moved to its
 * number in cvx. */
KERNEL simplex_compact_faces(MomentOps o) {
    size_t v = thread_index();
    if (v >= o.n_v || at(o.cto)[v] == NONE) return;
    size_t off = V(v, M_FACES), len = V(v, M_FACE_LEN), j = 0;
    for (size_t i = 0; i < len; i++) {
        size_t c = FC(off + i);
        if (at(o.cto)[c] != NONE) FC(off + j++) = at(o.cto)[c];
    }
    if (j != len) {
        vput(o, v, M_FACE_LEN, j);
        if (V(v, M_DEPTH) == 1) SUB(&at(o.port_held)[V(v, M_LAST)], len - j);
    }
    for (size_t w = 0; w < o.vp.words; w++) at(o.cvx)[at(o.cto)[v] * (o.vp.words + 1 + 1) + w] = at(o.vx)[v * o.vp.words + w];
    for (size_t w = 0; w < 1 + 1; w++) at(o.cvx)[at(o.cto)[v] * (o.vp.words + 1 + 1) + o.vp.words + w] = at(o.epochs)[(v << 1) + w];
}

/* Lane t: below the kept, record t back from cvx; below the places, place t's waves numbered anew; below the ports, port t's. */
KERNEL simplex_compact_back(MomentOps o) {
    size_t t = thread_index();
    if (t < o.cbin) { /* cbin: here, the vertices kept */
        for (size_t w = 0; w < o.vp.words; w++) at(o.vx)[t * o.vp.words + w] = at(o.cvx)[t * (o.vp.words + 1 + 1) + w];
        for (size_t w = 0; w < 1 + 1; w++) at(o.epochs)[(t << 1) + w] = at(o.cvx)[t * (o.vp.words + 1 + 1) + o.vp.words + w];
    }
    if (t < o.places) {
        size_t *act = at(o.act) + t * o.cap, *prev = at(o.prev) + t * o.cap;
        for (size_t k = 0; k < at(o.alen)[t]; k++) act[k] = at(o.cto)[act[k]];
        for (size_t k = 0; k < at(o.plen)[t]; k++) prev[k] = at(o.cto)[prev[k]];
    }
    if (t < o.ports) at(o.port_v)[t] = at(o.cto)[at(o.port_v)[t]];
}

/* ---- the pools packed anew after letting go: every kept vertex's runs laid end to end in its room, the free lists emptied ---- */

/* Lane b: the rooms of run b's vertices' edges and faces, into cbins[2b] and cbins[2b + 1] (the host adds them up). */
KERNEL simplex_pack_rooms(MomentOps o) {
    size_t b = thread_index(), from = b * o.cblock, e = 0, f = 0;
    if (from >= o.n_v) return;
    for (size_t v = from; v < from + o.cblock && v < o.n_v; v++) e += room_held(V(v, M_EDGE_LEN)), f += room_held(V(v, M_FACE_LEN));
    at(o.cbins)[b << 1] = e, at(o.cbins)[(b << 1) + 1] = f;
}

/* Lane b: each of run b's vertices' new places, from where cbins says its run begins, into cmark (edges) and cto (faces). */
KERNEL simplex_pack_move(MomentOps o) {
    size_t b = thread_index(), from = b * o.cblock, e = at(o.cbins)[b << 1], f = at(o.cbins)[(b << 1) + 1];
    if (from >= o.n_v) return;
    for (size_t v = from; v < from + o.cblock && v < o.n_v; v++)
        at(o.cmark)[v] = e, at(o.cto)[v] = f, e += room_held(V(v, M_EDGE_LEN)), f += room_held(V(v, M_FACE_LEN));
}

static size_t packed_of(MomentOps o, size_t room, size_t c) { /* the vertex whose new room (in room, cmark or cto) holds place c */
    size_t lo = 0, hi = o.n_v;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (at(room)[mid] <= c) lo = mid + 1;
        else hi = mid;
    }
    return lo - 1;
}

/* Lane c: the c-th edge of the pools packed anew and the c-th face, each copied to cvx (the edges' words, then the faces past cbin
 * words of edges) from where its vertex's run lies: a lane an edge, where a run a lane took the gigabyte's level 1 a third of its
 * time by the last sixteenth, copying every edge its hubs held one after another. */
KERNEL simplex_pack_copy(MomentOps o) {
    size_t c = thread_index(), w = o.ep.words;
    if (c < o.from) {
        size_t v = packed_of(o, o.cmark, c), j = c - at(o.cmark)[v];
        if (j < V(v, M_EDGE_LEN))
            for (size_t k = 0; k < w; k++) at(o.cvx)[c * w + k] = at(o.ex)[(V(v, M_EDGES) + j) * w + k];
    }
    if (c < o.to) {
        size_t v = packed_of(o, o.cto, c), j = c - at(o.cto)[v];
        if (j < V(v, M_FACE_LEN)) at(o.cvx)[o.cbin + c] = FC(V(v, M_FACES) + j);
    }
}

/* Lane t: below the edges' words, word t back into the edges' pool; below the faces, face t; below the vertices, vertex t's runs
 * where they now lie (cblock: 0 edges, 1 faces, else both). */
KERNEL simplex_pack_back(MomentOps o) {
    size_t t = thread_index();
    if (t < o.from) at(o.ex)[t] = at(o.cvx)[t];
    if (t < o.to) FC(t) = at(o.cvx)[o.cbin + t];
    if (t < o.n_v) {
        if (o.cblock != 1) vput(o, t, M_EDGES, at(o.cmark)[t]);
        if (o.cblock != 0) vput(o, t, M_FACES, at(o.cto)[t]);
    }
}

static size_t asked_edges(MomentOps o, size_t v) { /* the ports asked of v by no earlier lane (simplex_moment_firsts) */
    if (v == o.ground) return o.ports - V(v, M_EDGE_LEN);
    size_t k = 0;
    for (size_t a = V(v, M_ASKED); a != NONE; a = at(o.next)[a]) k += at(o.rp)[a] != NONE;
    return k;
}

static size_t new_faces(MomentOps o, size_t u0) {
    size_t r = 0;
    for (size_t a = V(u0, M_FACES_ASKED); a != NONE; a = at(o.fnext)[a]) r += at(o.creator)[a];
    return r;
}

/* The room the runs that must move need: edges, then faces. */
KERNEL simplex_moment_need(MomentOps o) {
    size_t t = thread_index(), ne = at(o.lists)[L_ETOUCH];
    if (t < ne) {
        size_t v = etouch(o)[t], len = V(v, M_EDGE_LEN), k = asked_edges(o, v), *a = at(o.edge_at) + t * EA_WORDS;
        size_t tail = len - V(v, M_SORTED) + k; /* merged where its tail would pass the square root of its run, or the run moves */
        bool merged = v != o.ground && k && (len + k > room_held(len) || times(tail, tail) > len + k);
        a[EA_LEN] = len, a[EA_SORTED] = V(v, M_SORTED), a[EA_COUNT] = merged ? len + k : 0; /* each edge of its run with the new
                                                                                          * ones a lane */
        if (len + k > room_held(len)) ADD(&at(o.lists)[L_NEED_E], room_of(len + k));
        return;
    }
    if ((t -= ne) >= at(o.lists)[L_FTOUCH]) return;
    size_t u0 = ftouch(o)[t], len = V(u0, M_FACE_LEN), r = new_faces(o, u0), *f = at(o.face_at) + t * FA_WORDS;
    f[FA_LEN] = len, f[FA_COUNT] = r ? len + r : 0; /* each face of its run with the new ones a lane */
    if (len + r > room_held(len)) ADD(&at(o.lists)[L_NEED_F], room_of(len + r));
}

/* Fused fblocks (j < o.from) + eblocks (j >= o.from): both independent block reductions in one launch. */
KERNEL simplex_moment_efblocks(MomentOps o) {
    size_t idx = thread_index();
    if (idx < o.from) {
        size_t j = idx, from = j * o.stride, nf = at(o.lists)[L_FTOUCH], r = 0;
        if (from >= nf) return;
        for (size_t t = from; t < nf && t < from + o.stride; t++) r = plus(r, at(o.face_at)[t * FA_WORDS + FA_COUNT]);
        at(o.rank_to)[j] = r;
        return;
    }
    size_t j = idx - o.from, from = j * o.stride, ne = at(o.lists)[L_ETOUCH], r = 0;
    if (from >= ne) return;
    for (size_t t = from; t < ne && t < from + o.stride; t++) r = plus(r, at(o.edge_at)[t * EA_WORDS + EA_COUNT]);
    at(o.erank)[j] = r;
}

/* Fused frank (t < o.places) + erank (t >= o.places): both independent prefix scans in one launch. */
KERNEL simplex_moment_efrank(MomentOps o) {
    size_t idx = thread_index();
    if (idx < o.places) {
        size_t t = idx, nf = at(o.lists)[L_FTOUCH];
        if (!t && !nf) at(o.lists)[L_FLANES] = 0;
        if (t >= nf) return;
        size_t j = t / o.stride, r = 0;
        for (size_t k = 0; k < j; k++) r = plus(r, at(o.rank_to)[k]);
        for (size_t k = j * o.stride; k < t; k++) r = plus(r, at(o.face_at)[k * FA_WORDS + FA_COUNT]);
        at(o.face_at)[t * FA_WORDS + FA_BASE] = r;
        if (t + 1 == nf) at(o.lists)[L_FLANES] = plus(r, at(o.face_at)[t * FA_WORDS + FA_COUNT]);
        return;
    }
    size_t t = idx - o.places, ne = at(o.lists)[L_ETOUCH];
    if (!t && !ne) at(o.lists)[L_ELANES] = 0;
    if (t >= ne) return;
    size_t j = t / o.stride, r = 0;
    for (size_t k = 0; k < j; k++) r = plus(r, at(o.erank)[k]);
    for (size_t k = j * o.stride; k < t; k++) r = plus(r, at(o.edge_at)[k * EA_WORDS + EA_COUNT]);
    at(o.edge_at)[t * EA_WORDS + EA_BASE] = r;
    if (t + 1 == ne) at(o.lists)[L_ELANES] = plus(r, at(o.edge_at)[t * EA_WORDS + EA_COUNT]);
}

static const size_t *edges_of(MomentOps o, size_t c, size_t *t) { /* the vertex asked for edges whose lanes hold lane c */
    size_t lo = 0, hi = at(o.lists)[L_ETOUCH];
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (at(o.edge_at)[mid * EA_WORDS + EA_BASE] <= c) lo = mid + 1;
        else hi = mid;
    }
    return at(o.edge_at) + (*t = lo - 1) * EA_WORDS;
}

static const size_t *face_of(MomentOps o, size_t c, size_t *t);

/* Fused ecopy (idx < L_ELANES) + fcopy (idx >= L_ELANES), compacting unique asks once per touched vertex. */
KERNEL simplex_moment_efcopy(MomentOps o) {
    size_t idx = thread_index(), el = at(o.lists)[L_ELANES];
    if (idx < el) {
        size_t c = idx, t, w = o.ep.words;
        const size_t *a = edges_of(o, c, &t);
        size_t j = c - a[EA_BASE], len = a[EA_LEN];
        if (j < len) {
            for (size_t k = 0; k < w; k++) at(o.edge_tmp)[c * w + k] = at(o.ex)[(a[EA_OLD] + j) * w + k];
        } else if (j == len) {
            size_t v = etouch(o)[t], q = 0;
            for (size_t r = V(v, M_ASKED); r != NONE; r = at(o.next)[r])
                if (at(o.rp)[r] != NONE) at(o.edge_tmp)[(a[EA_BASE] + len + q++) * w] = at(o.ry)[r];
        }
        return;
    }
    size_t c = idx - el, t;
    if (c >= at(o.lists)[L_FLANES]) return;
    const size_t *f = face_of(o, c, &t);
    size_t j = c - f[FA_BASE], len = f[FA_LEN];
    if (j < len) at(o.face_tmp)[c] = FC(f[FA_OLD] + j);
    else if (j == len) {
        size_t u0 = ftouch(o)[t], q = 0;
        for (size_t a = V(u0, M_FACES_ASKED); a != NONE; a = at(o.fnext)[a])
            if (at(o.creator)[a]) at(o.face_tmp)[f[FA_BASE] + len + q++] = at(o.vid)[a];
    }
}

static size_t *tail_ports(MomentOps o) { return at(o.edge_tmp) + times(at(o.lists)[L_ELANES], o.ep.words); }

static size_t ports_below(const size_t *port, size_t n, size_t p) { /* how many of n ports in order are below p, by halving */
    size_t lo = 0;
    while (lo < n) {
        size_t mid = lo + ((n - lo) >> 1);
        if (port[mid] < p) lo = mid + 1;
        else n = mid;
    }
    return lo;
}

/* Fused etail (idx < L_ELANES) + new-face sort (idx >= L_ELANES), O(k) over compacted asks. */
KERNEL simplex_moment_etail_fmerge(MomentOps o) {
    size_t idx = thread_index(), el = at(o.lists)[L_ELANES];
    if (idx < el) {
        size_t c = idx, t, w = o.ep.words;
        const size_t *a = edges_of(o, c, &t), *was = at(o.edge_tmp) + a[EA_BASE] * w;
        size_t len = a[EA_LEN], sorted = a[EA_SORTED], n = a[EA_COUNT], j = c - a[EA_BASE], below = 0;
        if (j < sorted) return;
        size_t p = j < len ? field_off(&o.ep, was[j * w + o.ep.at[X_PORT]], X_PORT, false) : was[j * w];
        for (size_t i = sorted; i < len; i++)
            if (field_off(&o.ep, was[i * w + o.ep.at[X_PORT]], X_PORT, false) < p) below++;
        for (size_t i = len; i < n; i++)
            if (was[i * w] < p) below++;
        tail_ports(o)[a[EA_BASE] + sorted + below] = p;
        return;
    }
    size_t c = idx - el, fl = at(o.lists)[L_FLANES], t;
    if (c >= fl) return;
    const size_t *f = face_of(o, c, &t);
    size_t len = f[FA_LEN], n = f[FA_COUNT], j = c - f[FA_BASE];
    if (j < len) return;
    size_t vid = at(o.face_tmp)[c], p = V(vid, M_LAST), below = 0;
    for (size_t i = len; i < n; i++)
        if (V(at(o.face_tmp)[f[FA_BASE] + i], M_LAST) < p) below++;
    at(o.face_tmp)[fl + f[FA_BASE] + len + below] = vid;
}

/* Fused emerge (idx < L_ELANES) + O(log r) fmerge (idx < L_ELANES + L_FLANES). */
KERNEL simplex_moment_emerge_onward(MomentOps o) {
    size_t idx = thread_index(), el = at(o.lists)[L_ELANES], fl = at(o.lists)[L_FLANES];
    if (idx < el) {
        size_t c = idx, t, w = o.ep.words;
        const size_t *a = edges_of(o, c, &t), *was = at(o.edge_tmp) + a[EA_BASE] * w, *tp = tail_ports(o) + a[EA_BASE];
        size_t v = etouch(o)[t], len = a[EA_LEN], sorted = a[EA_SORTED], n = a[EA_COUNT], j = c - a[EA_BASE], to = a[EA_NEW], at_;
        size_t p = j < len ? field_off(&o.ep, was[j * w + o.ep.at[X_PORT]], X_PORT, false) : was[j * w];
        if (j < sorted) at_ = j + ports_below(tp + sorted, n - sorted, p);
        else {
            size_t lo = 0, hi = sorted;
            while (lo < hi) {
                size_t mid = lo + ((hi - lo) >> 1);
                if (field_off(&o.ep, was[mid * w + o.ep.at[X_PORT]], X_PORT, false) < p) lo = mid + 1;
                else hi = mid;
            }
            at_ = lo + ports_below(tp + sorted, n - sorted, p);
        }
        if (j < len) {
            for (size_t q = 0; q < w; q++) at(o.ex)[(to + at_) * w + q] = was[j * w + q];
            if (p == a[EA_TOP]) vput(o, v, M_TOP, at_);
        } else eput(o, to + at_, p, 0), ADD(&at(o.port_held)[p], 1);
        return;
    }
    if (idx >= el + fl) return;
    size_t c = idx - el, t;
    const size_t *f = face_of(o, c, &t);
    size_t len = f[FA_LEN], n = f[FA_COUNT], r = n - len, j = c - f[FA_BASE], to = f[FA_NEW];
    const size_t *old_f = at(o.face_tmp) + f[FA_BASE], *new_f = at(o.face_tmp) + fl + f[FA_BASE] + len;
    if (j < len) {
        size_t child = old_f[j], p = V(child, M_LAST), lo = 0, hi = r;
        while (lo < hi) {
            size_t mid = lo + ((hi - lo) >> 1);
            if (V(new_f[mid], M_LAST) < p) lo = mid + 1;
            else hi = mid;
        }
        FC(to + j + lo) = child;
    } else {
        size_t q = j - len, child = new_f[q], p = V(child, M_LAST), lo = 0, hi = len;
        while (lo < hi) {
            size_t mid = lo + ((hi - lo) >> 1);
            if (V(old_f[mid], M_LAST) < p) lo = mid + 1;
            else hi = mid;
        }
        FC(to + lo + q) = child;
    }
}

/* Parallel 2-pass chunked Fenwick build across L_ELANES using edge_tmp[c] (free after emerge).
 * Chunk size B = SPAN_PLACES (power of 2) keeps every r < B strictly inside its chunk. */
KERNEL simplex_moment_esums_local(MomentOps o) {
    size_t B = SPAN_PLACES, g = thread_index(), elanes = at(o.lists)[L_ELANES];
    size_t c_lo = times(g, B), c_hi = plus(c_lo, B);
    if (c_lo >= elanes) return;
    if (c_hi > elanes) c_hi = elanes;
    size_t pref[SPAN_PLACES];
    size_t c = c_lo;
    while (c < c_hi) {
        size_t t;
        const size_t *a = edges_of(o, c, &t);
        size_t base = a[EA_BASE], n = a[EA_COUNT], off = a[EA_NEW];
        size_t j = c - base;
        if (j & (B - 1)) {
            j = (j + B) & ~(B - 1);
            c = plus(base, j < n ? j : n);
            continue;
        }
        size_t lim = n - j < B ? n - j : B, run = 0;
        for (size_t r = 1; r <= lim; r++) {
            run = plus(run, EC(off + j + r - 1));
            pref[r - 1] = run;
            if (r < B) {
                size_t low = r & (~r + 1);
                eset(o, off + j + r - 1, X_SUM, low == r ? run : run - pref[r - low - 1]);
            }
        }
        if (lim == B) at(o.edge_tmp)[c] = run;
        c = plus(c, lim);
    }
}

KERNEL simplex_moment_esums_top(MomentOps o) {
    size_t B = SPAN_PLACES, g = thread_index(), elanes = at(o.lists)[L_ELANES];
    size_t c_lo = times(g, B), c_hi = plus(c_lo, B);
    if (c_lo >= elanes) return;
    if (c_hi > elanes) c_hi = elanes;
    size_t c = c_lo;
    while (c < c_hi) {
        size_t t;
        const size_t *a = edges_of(o, c, &t);
        size_t base = a[EA_BASE], n = a[EA_COUNT], off = a[EA_NEW];
        size_t j = c - base;
        if (j & (B - 1)) {
            j = (j + B) & ~(B - 1);
            c = plus(base, j < n ? j : n);
            continue;
        }
        if (j + B <= n) {
            size_t m = j / B + 1, back = m & (~m + 1), s = 0;
            for (size_t q = m - back; q < m; q++) s = plus(s, at(o.edge_tmp)[plus(base, times(q, B))]);
            eset(o, off + j + B - 1, X_SUM, s);
        }
        c = plus(c, n - j < B ? n - j : B);
    }
}

/* A vertex asked for faces: room for them with the faces it had (simplex_moment_fmerge), the run moved where it is full. */
static void faces_in(MomentOps o, size_t t) {
    size_t u0 = ftouch(o)[t], len = V(u0, M_FACE_LEN), off = V(u0, M_FACES), r = new_faces(o, u0), *f = at(o.face_at) + t * FA_WORDS;
    if (!r) return;
    f[FA_OLD] = f[FA_NEW] = off;
    if (len + r > room_held(len)) {
        f[FA_NEW] = room_taken(o, true, room_of(len + r), t);
        if (len) room_let_go(o, true, off, room_held(len));
    }
    vput(o, u0, M_FACES, f[FA_NEW]), vput(o, u0, M_FACE_LEN, len + r);
}

static const size_t *face_of(MomentOps o, size_t c, size_t *t) { /* the vertex asked for faces whose lanes hold lane c */
    size_t lo = 0, hi = at(o.lists)[L_FTOUCH];
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (at(o.face_at)[mid * FA_WORDS + FA_BASE] <= c) lo = mid + 1;
        else hi = mid;
    }
    return at(o.face_at) + (*t = lo - 1) * FA_WORDS;
}

/* A vertex's room for its new edges, the run moved where it is full; the ground's new edges, the ports first heard in their order,
 * each with its running sum. */
static void edges_in(MomentOps o, size_t t) {
    size_t v = etouch(o)[t], len = V(v, M_EDGE_LEN), off = V(v, M_EDGES), k = asked_edges(o, v);
    if (v != o.ground) { /* the new edges put on its tail (simplex_moment_place), or the run merged with them in its ports' order
                          * (simplex_moment_emerge), moved where it is full */
        size_t *a = at(o.edge_at) + t * EA_WORDS;
        if (!a[EA_COUNT]) {
            vput(o, v, M_EDGE_LEN, len + k);
            return;
        }
        a[EA_OLD] = a[EA_NEW] = off, a[EA_TOP] = len ? EP(off + V(v, M_TOP)) : NONE;
        if (len + k > room_held(len)) {
            a[EA_NEW] = room_taken(o, false, room_of(len + k), t);
            if (len) room_let_go(o, false, off, room_held(len));
        }
        vput(o, v, M_EDGES, a[EA_NEW]), vput(o, v, M_EDGE_LEN, len + k), vput(o, v, M_SORTED, len + k);
        return;
    }
    if (len + k > room_held(len)) {
        size_t moved = room_taken(o, false, room_of(len + k), t);
        for (size_t j = 0; j < len; j++) ecopy(o, moved + j, off + j);
        if (len) room_let_go(o, false, off, room_held(len));
        vput(o, v, M_EDGES, off = moved);
    }
    for (size_t made = 0; made < k; made++) {
        eput(o, off + len, len, 0), vput(o, v, M_EDGE_LEN, ++len);
        at(o.gsums)[len - 1] = ground_before(o, len - 1) - ground_before(o, len - (len & (~len + 1)));
    }
}

/* Fused place (idx < L_REQ) + onward (idx >= L_REQ), strictly after fmerge completes. */
KERNEL simplex_moment_place(MomentOps o) {
    size_t r = thread_index(), req = at(o.lists)[L_REQ];
    if (r >= req) {
        size_t t = r - req, cap = o.cap, i = cap ? t / cap : o.places, k = cap ? t % cap : 0;
        if (i >= o.places) return;
        size_t pl = place_of(o, i);
        if (k < at(o.alen)[pl]) at(o.chain)[i * (cap + 1) + k] = child_of(o, at(o.act)[pl * cap + k], at(o.port_v)[y_of(o, i)]);
        return;
    }
    size_t v = at(o.rv)[r], a = r, at_ = 0, k = 0;
    if (v == o.ground || V(v, M_SORTED) == V(v, M_EDGE_LEN)) {
        at(o.re)[r] = V(v, M_EDGES) + (v == o.ground ? at(o.ry)[r] : edge_at(o, v, at(o.ry)[r]));
        return;
    }
    if (at(o.rp)[r] == NONE)
        for (size_t b = V(v, M_ASKED); b != NONE; b = at(o.next)[b])
            if (at(o.ry)[b] == at(o.ry)[r] && at(o.rp)[b] != NONE) a = b;
    for (size_t b = V(v, M_ASKED); b != NONE; b = at(o.next)[b])
        if (at(o.rp)[b] != NONE) k++, at_ += at(o.rp)[b] < at(o.rp)[a];
    size_t e = V(v, M_EDGES) + V(v, M_EDGE_LEN) - k + at_;
    at(o.re)[r] = e;
    if (a == r) eput(o, e, at(o.ry)[r], 0), ADD(&at(o.port_held)[at(o.ry)[r]], 1);
}

/* The vertices asked of: their new edges, then their new faces. */
KERNEL simplex_moment_made(MomentOps o) {
    size_t t = thread_index(), ne = at(o.lists)[L_ETOUCH];
    if (t < ne) edges_in(o, t);
    else if (t - ne < at(o.lists)[L_FTOUCH]) faces_in(o, t - ne);
}

static bool above(MomentOps o, size_t v, size_t j, size_t top) { /* edge j holds more than the top, or as much at a lesser port */
    size_t off = V(v, M_EDGES);
    return EC(off + j) > EC(off + top) || (EC(off + j) == EC(off + top) && EP(off + j) < EP(off + top));
}

/* Each count of the moment, its edge against its vertex's top: counts only grow, so a vertex's top is the one it had or an edge
 * the moment counted, the least port among those holding most. */
KERNEL simplex_moment_tops(MomentOps o) {
    size_t t = thread_index(), lanes = times(o.places, o.cap + 1), v, j;
    if (!t) at(o.lists)[L_LANES] = 0; /* cleared for the next moment without a host DMA */
    if (t < lanes) {
        size_t i = t / (o.cap + 1), k = t % (o.cap + 1);
        if (i >= o.places || k >= at(o.n_counted)[i] || !at(o.has)[t]) return;
        v = at(o.counted)[t], j = edge_find(o, v, y_of(o, i)) - V(v, M_EDGES); /* where the merge left it */
    } else {
        if ((t -= lanes) >= at(o.lists)[L_REQ]) return;
        v = at(o.rv)[t], j = at(o.re)[t] - V(v, M_EDGES);
    }
    size_t *w = vword(o, v, M_TOP), was = __atomic_load_n(w, __ATOMIC_RELAXED);
    while (above(o, v, j, field_off(&o.vp, was, M_TOP, false)) &&
           !__atomic_compare_exchange_n(w, &was, field_on(&o.vp, was, M_TOP, j), false, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {}
}

/* Lane v: a vertex laid again in fields packed anew, from those it was packed in (vq) into vx_to; lane e likewise an edge. */
/* (Each record read whole before it is written, so a record keeping its words is laid again where it lies.) */
KERNEL simplex_moment_vpack(RepackOps o) {
    size_t v = o.from + thread_index();
    if (v >= o.to) return;
    const size_t *r = at(o.vx) + v * o.vq.words;
    size_t x[M_FIELDS], *w = at(o.vx_to) + v * o.vp.words;
    for (size_t f = 0; f < M_FIELDS; f++) x[f] = field_off(&o.vq, r[o.vq.at[f]], f, may_be_none(f));
    for (size_t k = 0; k < o.vp.words; k++) w[k] = 0;
    for (size_t f = 0; f < M_FIELDS; f++) w[o.vp.at[f]] = field_on(&o.vp, w[o.vp.at[f]], f, x[f]);
}

KERNEL simplex_moment_epack(RepackOps o) {
    size_t e = o.from + thread_index();
    if (e >= o.to) return;
    const size_t *r = at(o.ex) + e * o.eq.words;
    size_t x[X_FIELDS], *w = at(o.ex_to) + e * o.ep.words;
    for (size_t f = 0; f < X_FIELDS; f++) x[f] = field_off(&o.eq, r[o.eq.at[f]], f, false);
    for (size_t k = 0; k < o.ep.words; k++) w[k] = 0;
    for (size_t f = 0; f < X_FIELDS; f++) w[o.ep.at[f]] |= (x[f] & o.ep.mask[f]) << o.ep.shift[f]; /* a free room's link is let go
                                                                                                * with it: what does not fit is cut */
}

/* Lane v: a vertex of a part brought back to the cores, its edges' and faces' runs gathered where the part's lie together. */
KERNEL simplex_moment_stage(MomentOps o) {
    size_t v = o.from + thread_index();
    if (v >= o.to) return;
    const size_t *at_ = at(o.stage_at) + ((v - o.from) << 1);
    size_t e = V(v, M_EDGES), el = V(v, M_EDGE_LEN), f = V(v, M_FACES), fl = V(v, M_FACE_LEN), w = o.ep.words;
    for (size_t k = 0; k < el * w; k++) at(o.stage_e)[at_[0] + k] = at(o.ex)[e * w + k];
    for (size_t k = 0; k < fl; k++) at(o.stage_f)[at_[1] + k] = FC(f + k);
}

/* Lane c: a cell of the tubes' table laid again with rows as long as the moment's junctions need, the cell its row held there, or
 * nought. Its row is the last whose cells begin at or before it. */
KERNEL simplex_moment_regrow(MomentOps o) {
    size_t c = thread_index();
    if (c >= o.n_cells) return;
    const size_t *to = at(o.tube_row_to), *was = at(o.tube_row);
    size_t lo = 0, hi = times(times(o.tube_p, o.tube_p), o.tube_d);
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (to[mid << 1] <= c) lo = mid + 1;
        else hi = mid;
    }
    size_t r = lo - 1, j = c - to[r << 1], *cell = at(o.tube_to) + (c << 1);
    const size_t *from = at(o.tube) + ((was[r << 1] + j) << 1);
    cell[0] = j < was[(r << 1) + 1] ? from[0] : 0, cell[1] = j < was[(r << 1) + 1] ? from[1] : 0;
}

/* A vertex whose counts changed: its tube's row long enough for it. */
KERNEL simplex_moment_touched(MomentOps o) {
    size_t t = thread_index();
    if (t >= at(o.lists)[L_TOUCHED]) return;
    size_t v = counted_v(o)[t], off = V(v, M_EDGES), len = V(v, M_EDGE_LEN);
    size_t pn = places_of(V(v, M_N)), pt = places_of(EC(off + V(v, M_TOP))), pd = places_of(V(v, M_DEPTH));
    if (pn >= o.tube_p || pt >= o.tube_p || pd >= o.tube_d) CARD_STOP();
    size_t w = (pd * o.tube_p + pt) * o.tube_p + pn, lt = o.unified ? places_of(len) : len;
    if (lt >= at(o.tube_row)[(w << 1) + 1]) MAX(&at(o.tube_need)[w], lt + 1), OR(&at(o.lists)[L_GROW], 1);
}

/* Lane i: retire a single place's ephemeral wave and stretch rings on the card without global stall. */
KERNEL simplex_moment_retire(MomentOps o) {
    size_t i = thread_index();
    if (i >= o.places) return;
    size_t pl = at(o.y)[i];
    if (pl >= o.packs) return;
    at(o.alen)[pl] = 0;
    at(o.plen)[pl] = 0;
    for (size_t k = 0; k < o.n_str; k++) {
        size_t span = str_span(o, k);
        size_t *r = str_of(o, k, pl);
        r[R_N] = r[R_AT] = r[R_TYPES] = r[R_ONCE] = r[R_TWICE] = 0;
        r[R_HEAD + span + span + span] = 0;
    }
}

/* Read-only cumulative flow at port p (<= o.np) over a sorted active chain act[0..na) plus ground on live Laid VRAM. */
static size_t probe_cum(MomentOps o, const size_t *act, size_t na, size_t p) {
    size_t wave = o.wave, lo = 0, np = o.np;
    for (size_t k = 0; k <= na; k++) {
        size_t v = k < na ? act[k] : o.ground, whole = 0;
        Deal d = {0};
        if (!V(v, M_N) || !wave || !share_of(o, v, &d, &whole) || !d.total) continue;
        d.held = times(wave, d.held) / whole;
        wave -= d.held;
        if (v == o.ground) {
            size_t gl = V(v, M_EDGE_LEN);
            lo = plus(lo, dealt(d, ground_run(o, d, p < gl ? p : gl)));
        } else {
            size_t dummy = NONE;
            lo = plus(lo, dealt(d, edge_look(o, d, v, p, &dummy)));
        }
    }
    size_t base = np ? wave / np : 0, rest = np ? wave % np : 0;
    lo = plus(lo, plus(times(base, p), p < rest ? p : rest));
    return lo;
}

static size_t probe_flow_at(MomentOps o, const size_t *act, size_t na, size_t p) {
    if (p >= o.np) return 0;
    size_t a = probe_cum(o, act, na, p), b = probe_cum(o, act, na, p + 1);
    return b >= a ? b - a : 0;
}

/* Lane i: read-only live Laid Field fiber step (FIBER_PROBE / FIBER_NAVIGATE / FIBER_PROPOSE) in O(log(np)*na*log(deg))
 * with zero graph duplication and zero mutation of o.vx/ex/fx.
 * Inputs:  o.stage_at = act[n * stride], o.stage_e = meta[n * 4] (alen, clamped_port, rem, hop),
 *          o.from = n_fibers, o.to = act_stride.
 * Outputs: o.stage_f = out[n * 5] (port, flow, lo, best, most); updates act & meta[0]=alen when hop != 0. */
KERNEL simplex_moment_probe(MomentOps o) {
    size_t i = thread_index();
    if (i >= o.from) return;
    size_t stride = o.to, np = o.np;
    size_t *act = at(o.stage_at) + times(i, stride);
    size_t *meta = at(o.stage_e) + (i << 1 << 1);
    size_t *out = at(o.stage_f) + times(i, (1 << 1 << 1) + 1);
    size_t na = meta[0], clamped = meta[1], rem = meta[1 + 1], do_hop = meta[1 + 1 + 1];
    if (na > stride) na = stride;
    /* Insertion-sort active contexts deepest-first (tie-break lesser vertex), matching Simplex chain order. */
    for (size_t a = 1; a < na; a++) {
        size_t v = act[a], b = a;
        while (b && deeper(o, v, act[b - 1])) act[b] = act[b - 1], b--;
        act[b] = v;
    }
    size_t best = NONE, most = 0;
    for (size_t k = 0; k <= na; k++) {
        size_t v = k < na ? act[k] : o.ground;
        if (!V(v, M_N)) continue;
        size_t p = EP(V(v, M_EDGES) + V(v, M_TOP));
        if (p >= np) continue;
        size_t f = probe_flow_at(o, act, na, p);
        if (best == NONE || f > most || (f == most && p < best)) best = p, most = f;
    }
    size_t y = NONE, fy = 0, lo = 0;
    if (clamped != NONE) {
        y = clamped;
        if (y < np) lo = probe_cum(o, act, na, y), fy = probe_cum(o, act, na, y + 1) - lo;
    } else if (np) {
        size_t half = SPAN_PLACES >> 1;
        if (!(rem >> half)) {
            y = best != NONE ? best : 0;
            lo = probe_cum(o, act, na, y), fy = probe_cum(o, act, na, y + 1) - lo;
        } else {
            size_t r = rem & (o.wave - 1), lo_p = 0, hi_p = np;
            while (lo_p + 1 < hi_p) {
                size_t mid = lo_p + ((hi_p - lo_p) >> 1);
                if (probe_cum(o, act, na, mid) <= r) lo_p = mid;
                else hi_p = mid;
            }
            y = lo_p;
            lo = probe_cum(o, act, na, y), fy = probe_cum(o, act, na, y + 1) - lo;
        }
    }
    out[0] = y, out[1] = fy, out[1 + 1] = lo, out[1 + 1 + 1] = best, out[1 << 1 << 1] = most;
    if (do_hop && y != NONE && y < np && stride) {
        size_t pv = at(o.port_v)[y], n_next = 0;
        /* In-place hop: compute children into tail slots or temp copy via second pass. Since children have strictly
         * greater depth than parents and act is sorted deepest-first, shift right by 1 from the end after checking! */
        size_t tmp_n = 0;
        for (size_t k = 0; k < na; k++) {
            size_t c = child_of(o, act[k], pv);
            if (c != NONE && (!o.deep_most || V(c, M_DEPTH) <= o.deep_most)) act[tmp_n++] = c;
        }
        if (tmp_n >= stride) tmp_n = stride - 1;
        for (size_t k = tmp_n; k > 0; k--) act[k] = act[k - 1];
        act[0] = pv;
        n_next = tmp_n + 1;
        meta[0] = n_next;
    }
}

/* Lane i's place moves on: what was active is what was, the port it heard fires, and each face from what was to that port. */
static void move(MomentOps o, size_t i) {
    size_t pl = place_of(o, i), cap = o.cap, *act = at(o.act) + pl * cap, *pv = at(o.prev) + pl * cap, na = at(o.alen)[pl];
    const size_t *onward = at(o.chain) + i * (cap + 1);
    for (size_t k = 0; k < na; k++) pv[k] = act[k];
    at(o.plen)[pl] = na;
    size_t port = at(o.port_v)[y_of(o, i)], n = 0;
    act[n++] = port;
    for (size_t k = 0; k < na; k++) {
        size_t c = onward[k];
        if (c == NONE || (o.deep_most && V(c, M_DEPTH) > o.deep_most)) continue; /* none deeper than her bound */
        if (n >= cap) CARD_STOP();
        act[n++] = c;
    }
    at(o.alen)[pl] = n;
    size_t half = SPAN_PLACES >> 1, mask = ((size_t)1 << half) - 1, inc_inf = (size_t)1 << half;
    size_t fy_full = (size_t)1 << (SPAN_PLACES - (1 + 1));
    size_t fy_i = (at(o.heard)[i * H_WORDS + H_MOST_BEST] & fy_full) ? o.wave : (at(o.heard)[i * H_WORDS + H_FLOW_LO] & mask);
    bool inflect = o.inflect_bin && (fy_i < (o.wave >> 1));
    for (size_t k = 0; k < n; k++) { /* each vertex crossed: epochs (low half) + inflection crossings (high half) */
        size_t *ep = &at(o.epochs)[(act[k] << 1) + 1];
        if (SWAP(&at(o.epochs)[act[k] << 1], o.epoch) != o.epoch) {
            if (!o.inflect_bin || (__atomic_load_n(ep, __ATOMIC_RELAXED) & mask) < mask) ADD(ep, 1);
        }
        if (inflect && (__atomic_load_n(ep, __ATOMIC_RELAXED) >> half) < mask) ADD(ep, inc_inf);
    }
    MAX(&at(o.lists)[L_WIDEST], n);
}

/* Every edge asked for, now made: its count; each lane's place moves on; and each run let go is free for a run of its room. */
KERNEL simplex_moment_move(MomentOps o) {
    size_t t = thread_index();
    if (t < at(o.lists)[L_FREED]) {
        const size_t *f = at(o.freed) + times(t, 1 + 1 + 1);
        size_t next = SWAP(free_head(o, f[1 + 1], f[1], t), f[0]);
        if (f[1 + 1]) FC(f[0]) = next;
        else at(o.ex)[f[0] * o.ep.words] = next;
    }
    if (t < at(o.lists)[L_FTOUCH]) vput(o, ftouch(o)[t], M_FACES_ASKED, NONE);
    if (t < at(o.lists)[L_REQ]) count_one(o, at(o.rv)[t], at(o.re)[t]), vput(o, at(o.rv)[t], M_ASKED, NONE);
    if (t < o.places) move(o, t);
}

CARD_RUN(simplex_moment_fresh, MomentOps)
CARD_RUN(simplex_moment_order, MomentOps)
CARD_RUN(simplex_moment_retire, MomentOps)
static size_t card_lg(size_t n) {
    size_t top = places_of(n) - 1, half = SPAN_PLACES >> 1, frac = half >> 1, y = top >= half - 1 ? n >> (top - (half - 1)) : n << ((half - 1) - top), r = top << frac;
    for (size_t i = 0; i < frac; i++) { y = (y * y) >> (half - 1); if (y >> half) y >>= 1, r |= (size_t)1 << (frac - 1 - i); }
    return r;
}
KERNEL simplex_moment_transfer(MomentOps o) {
    size_t t = thread_index(), stride = thread_count(), np = o.np, half = SPAN_PLACES >> 1, mask = ((size_t)1 << half) - 1, etot = 0;
    for (size_t v = t; v < o.n_v; v += stride) etot += V(v, M_EDGE_LEN);
    if (etot) ADD(&at(o.stage_e)[np], etot);
    for (size_t p = t; p < np; p += stride) {
        size_t v = at(o.port_v)[p], rn = 0, slo = 0, shi = 0;
        if (v < o.n_v && V(v, M_N)) for (size_t off = V(v, M_EDGES), el = V(v, M_EDGE_LEN), i = 0; i < el; i++) {
            size_t ep = EP(off + i), ec = EC(off + i);
            if (!ec || ep >= np) continue;
            ADD(&at(o.stage_at)[ep], ec), rn += ec;
            size_t lg = card_lg(ec), lo = (ec & mask) * lg, hi = (ec >> half) * lg, p0 = lo + (hi << half), p1 = slo + p0;
            if (p0 < lo) shi++; if (p1 < slo) shi++; slo = p1, shi += hi >> half;
        }
        at(o.stage_e)[p] = rn, at(o.stage_f)[p << 1] = slo, at(o.stage_f)[(p << 1) + 1] = shi;
    }
}
CARD_RUN(simplex_moment_probe, MomentOps)
/* Read-only GPU-laid outgoing edge lookup matching simplex_visit_seq deepest active context.
 * Inputs:  o.stage_at = ports[o.from], o.from = seq_len, o.to = out_cap.
 * Outputs: o.stage_e[0..n-1] = edge_port, o.stage_f[0..n-1] = edge_count,
 *          o.stage_e[o.to] = n_out, o.stage_f[o.to] = vertex_total_n. */
KERNEL simplex_moment_outgoing(MomentOps o) {
    if (thread_index()) return;
    size_t len = o.from, cap = o.to, v_act[SPAN_PLACES], v_next[SPAN_PLACES], v_len = 0;
    size_t *out_p = at(o.stage_e), *out_c = at(o.stage_f);
    out_p[cap] = 0, out_c[cap] = 0;
    if (!len || !cap || !o.np) return;
    const size_t *seq = at(o.stage_at);
    for (size_t i = 0; i < len; i++) {
        size_t p = seq[i], nl = 0;
        if (p < o.np) {
            size_t pv = at(o.port_v)[p];
            v_next[nl++] = pv;
            for (size_t j = 0; j < v_len && nl < SPAN_PLACES; j++) {
                size_t t = child_of(o, v_act[j], pv);
                if (t != NONE && (!o.deep_most || V(t, M_DEPTH) <= o.deep_most)) v_next[nl++] = t;
            }
        }
        v_len = nl;
        for (size_t j = 0; j < v_len; j++) v_act[j] = v_next[j];
    }
    size_t best_v = NONE, best_d = 0;
    for (size_t j = 0; j < v_len; j++) {
        size_t v = v_act[j];
        if (!V(v, M_N) || !V(v, M_EDGE_LEN)) continue;
        size_t d = V(v, M_DEPTH);
        if (best_v == NONE || d > best_d || (d == best_d && v < best_v)) best_v = v, best_d = d;
    }
    if (best_v == NONE) return;
    size_t off = V(best_v, M_EDGES), el = V(best_v, M_EDGE_LEN), n = 0;
    for (size_t i = 0; i < el; i++) {
        size_t ep = EP(off + i), ec = EC(off + i);
        if (!ec || ep >= o.np) continue;
        if (n < cap) out_p[n] = ep, out_c[n] = ec, n++;
        else {
            size_t mi = 0;
            for (size_t k = 1; k < cap; k++) if (out_c[k] < out_c[mi]) mi = k;
            if (ec > out_c[mi]) out_p[mi] = ep, out_c[mi] = ec;
        }
    }
    out_p[cap] = n, out_c[cap] = V(best_v, M_N);
}
CARD_RUN(simplex_moment_outgoing, MomentOps)
CARD_RUN(simplex_moment_transfer, MomentOps)
CARD_RUN(simplex_moment_flows, MomentOps)
CARD_RUN(simplex_moment_path, MomentOps)
CARD_RUN(simplex_moment_heard, MomentOps)
CARD_RUN(simplex_moment_count, MomentOps)
CARD_RUN(simplex_moment_told_meet, MomentOps)
CARD_RUN(simplex_moment_told_flow, MomentOps)
CARD_RUN(simplex_moment_told_rec, MomentOps)
CARD_RUN(simplex_moment_faces, MomentOps)
CARD_RUN(simplex_moment_blocks, MomentOps)
CARD_RUN(simplex_moment_rank, MomentOps)
CARD_RUN(simplex_moment_divide, MomentOps)
CARD_RUN(simplex_moment_firsts, MomentOps)
CARD_RUN(simplex_moment_lanes, MomentOps)
CARD_RUN(simplex_moment_unpack, MomentOps)
CARD_RUN(simplex_moment_pairs, MomentOps)
CARD_RUN(simplex_epochs_clear, MomentOps)
CARD_RUN(simplex_pack_rooms, MomentOps)
CARD_RUN(simplex_pack_move, MomentOps)
CARD_RUN(simplex_pack_copy, MomentOps)
CARD_RUN(simplex_pack_back, MomentOps)
CARD_RUN(simplex_compact_clear, MomentOps)
CARD_RUN(simplex_compact_hold, MomentOps)
CARD_RUN(simplex_compact_dead, MomentOps)
CARD_RUN(simplex_compact_bins, MomentOps)
CARD_RUN(simplex_compact_gone, MomentOps)
CARD_RUN(simplex_compact_edges, MomentOps)
CARD_RUN(simplex_compact_runs, MomentOps)
CARD_RUN(simplex_compact_ids, MomentOps)
CARD_RUN(simplex_compact_faces, MomentOps)
CARD_RUN(simplex_compact_back, MomentOps)
CARD_RUN(simplex_moment_need, MomentOps)
CARD_RUN(simplex_moment_made, MomentOps)
CARD_RUN(simplex_moment_move, MomentOps)
CARD_RUN(simplex_moment_place, MomentOps)
CARD_RUN(simplex_moment_tops, MomentOps)
CARD_RUN(simplex_moment_touched, MomentOps)
CARD_RUN(simplex_moment_regrow, MomentOps)
CARD_RUN(simplex_moment_vpack, RepackOps)
CARD_RUN(simplex_moment_stage, MomentOps)
CARD_RUN(simplex_moment_epack, RepackOps)
CARD_RUN(simplex_moment_efblocks, MomentOps)
CARD_RUN(simplex_moment_efrank, MomentOps)
CARD_RUN(simplex_moment_efcopy, MomentOps)
CARD_RUN(simplex_moment_etail_fmerge, MomentOps)
CARD_RUN(simplex_moment_emerge_onward, MomentOps)
CARD_RUN(simplex_moment_esums_local, MomentOps)
CARD_RUN(simplex_moment_esums_top, MomentOps)

#ifndef __NVPTX__
const CardLane moment_lanes[] = {
    {"simplex_moment_fresh", simplex_moment_fresh_lane}, {"simplex_moment_path", simplex_moment_path_lane},
    {"simplex_moment_order", simplex_moment_order_lane},
    {"simplex_moment_retire", simplex_moment_retire_lane}, {"simplex_moment_probe", simplex_moment_probe_lane}, {"simplex_moment_outgoing", simplex_moment_outgoing_lane}, {"simplex_moment_transfer", simplex_moment_transfer_lane}, {"simplex_moment_flows", simplex_moment_flows_lane},
    {"simplex_moment_told_meet", simplex_moment_told_meet_lane}, {"simplex_moment_told_flow", simplex_moment_told_flow_lane},
    {"simplex_moment_told_rec", simplex_moment_told_rec_lane},
    {"simplex_moment_heard", simplex_moment_heard_lane},
    {"simplex_moment_count", simplex_moment_count_lane}, {"simplex_moment_faces", simplex_moment_faces_lane},
    {"simplex_moment_blocks", simplex_moment_blocks_lane}, {"simplex_moment_rank", simplex_moment_rank_lane},
    {"simplex_moment_divide", simplex_moment_divide_lane}, {"simplex_moment_firsts", simplex_moment_firsts_lane},
    {"simplex_moment_lanes", simplex_moment_lanes_lane}, {"simplex_moment_unpack", simplex_moment_unpack_lane}, {"simplex_moment_pairs", simplex_moment_pairs_lane},
    {"simplex_epochs_clear", simplex_epochs_clear_lane}, {"simplex_pack_rooms", simplex_pack_rooms_lane},
    {"simplex_pack_move", simplex_pack_move_lane}, {"simplex_pack_copy", simplex_pack_copy_lane}, {"simplex_pack_back", simplex_pack_back_lane}, {"simplex_compact_clear", simplex_compact_clear_lane}, {"simplex_compact_hold", simplex_compact_hold_lane}, {"simplex_compact_dead", simplex_compact_dead_lane},
    {"simplex_compact_bins", simplex_compact_bins_lane}, {"simplex_compact_gone", simplex_compact_gone_lane}, {"simplex_compact_edges", simplex_compact_edges_lane},
    {"simplex_compact_runs", simplex_compact_runs_lane}, {"simplex_compact_ids", simplex_compact_ids_lane},
    {"simplex_compact_faces", simplex_compact_faces_lane}, {"simplex_compact_back", simplex_compact_back_lane},
    {"simplex_moment_need", simplex_moment_need_lane},
    {"simplex_moment_made", simplex_moment_made_lane},   {"simplex_moment_move", simplex_moment_move_lane},
    {"simplex_moment_place", simplex_moment_place_lane}, {"simplex_moment_tops", simplex_moment_tops_lane},
    {"simplex_moment_touched", simplex_moment_touched_lane}, {"simplex_moment_regrow", simplex_moment_regrow_lane},
    {"simplex_moment_vpack", simplex_moment_vpack_lane}, {"simplex_moment_epack", simplex_moment_epack_lane},
    {"simplex_moment_stage", simplex_moment_stage_lane},
    {"simplex_moment_efblocks", simplex_moment_efblocks_lane}, {"simplex_moment_efrank", simplex_moment_efrank_lane},
    {"simplex_moment_efcopy", simplex_moment_efcopy_lane}, {"simplex_moment_etail_fmerge", simplex_moment_etail_fmerge_lane},
    {"simplex_moment_emerge_onward", simplex_moment_emerge_onward_lane},
    {"simplex_moment_esums_local", simplex_moment_esums_local_lane}, {"simplex_moment_esums_top", simplex_moment_esums_top_lane},
    {NULL, NULL},
};
#endif
