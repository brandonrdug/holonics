/* Delay is a hypothesis about which observations can constrain one
 * another. A new direction cannot be evidence for its own alignment. */
#include "transport/alignment.h"
#include <stdlib.h>
#include <string.h>

struct Offset {
    Relation joint, output;
    size_t common, supported, refuted;
    bool confirmed;
};

void alignment_init(Alignment *s, size_t from, size_t to) {
    if (!from || !to) refuse("an alignment without two charts");
    *s = (Alignment){.from=from,.to=to,.width=hold_sum(from,to,"two clocks")};
    relation_init(&s->space,from,to);
}

static void retire(Alignment *s) {
    for (size_t i = 0; i < s->n; i++) {
        relation_free(&s->lag[i].joint);
        relation_free(&s->lag[i].output);
    }
    s->n = s->have = s->dropped = s->elected = s->waiting = 0, s->issued = false;
}

static Ratio delay(size_t i);
typedef unsigned __int128 u128_t;
typedef struct { u128_t *sy, *sx, *syy, *sxx, *syx; size_t n; } ApproxHalf;
struct ApproxLag { ApproxHalf h[1 + 1]; size_t sh_y, sh_x; };
static size_t u128_places(u128_t v) { size_t hi = (size_t)(v >> SPAN_PLACES); return hi ? SPAN_PLACES + hold_places(hi) : hold_places((size_t)v); }
enum : size_t { APX_HEADROOM = 4, APX_FACTORS = 3, APX_SPLIT_HEADROOM = 4, APX_WAIT_IDX = 8, APX_ZERO_BG_SH = 3 };
static size_t apx_cap(void) { return SPAN_PLACES - (HOLD_FRACTION >> 1) - APX_HEADROOM; }
static u128_t apx_v(const u128_t *a, const u128_t *b, size_t i, size_t m) { return !m ? a[i] : (m == 1 ? b[i] : a[i] + b[i]); }
static void apx_half_init(ApproxHalf *h, size_t f, size_t t) {
    h->sy = nought(f, sizeof *h->sy), h->sx = nought(t, sizeof *h->sx), h->syy = nought(f, sizeof *h->syy);
    h->sxx = nought(t, sizeof *h->sxx), h->syx = nought(hold_product(f, t, "approx lag"), sizeof *h->syx), h->n = 0;
}
static void apx_half_free(ApproxHalf *h) { free(h->sy), free(h->sx), free(h->syy), free(h->sxx), free(h->syx); *h = (ApproxHalf){0}; }
static void apx_shift(ApproxLag *l, size_t f, size_t t, size_t d, bool is_x) {
    for (size_t k = 0; k < (1 + 1); k++) {
        ApproxHalf *h = l->h + k;
        u128_t *s = is_x ? h->sx : h->sy, *ss = is_x ? h->sxx : h->syy;
        for (size_t i = 0; i < (is_x ? t : f); i++) s[i] >>= d, ss[i] >>= (d << 1);
        for (size_t i = 0; i < f * t; i++) h->syx[i] >>= d;
    }
    if (is_x) l->sh_x += d; else l->sh_y += d;
}
static void apx_hear(ApproxLag *l, size_t f, size_t t, const size_t *y, const size_t *x) {
    size_t bits = SPAN_PLACES / APX_FACTORS, lim = (size_t)1 << bits, my = 0, mx = 0;
    for (size_t a = 0; a < f; a++) if (y[a] > my) my = y[a];
    for (size_t b = 0; b < t; b++) if (x[b] > mx) mx = x[b];
    if ((my >> l->sh_y) >= lim) apx_shift(l, f, t, hold_places(my >> l->sh_y) - bits + 1, false);
    if ((mx >> l->sh_x) >= lim) apx_shift(l, f, t, hold_places(mx >> l->sh_x) - bits + 1, true);
    ApproxHalf *h = l->h + ((l->h[0].n + l->h[1].n) & 1);
    h->n++;
    for (size_t a = 0; a < f; a++) {
        u128_t u = y[a] >> l->sh_y;
        h->sy[a] += u, h->syy[a] += u * u;
        for (size_t b = 0; b < t; b++) h->syx[a * t + b] += u * (u128_t)(x[b] >> l->sh_x);
    }
    for (size_t b = 0; b < t; b++) { u128_t v = x[b] >> l->sh_x; h->sx[b] += v, h->sxx[b] += v * v; }
}
static size_t apx_score(const ApproxLag *l, size_t f, size_t t, size_t m, size_t *n_out) {
    const ApproxHalf *e = l->h, *o = l->h + 1;
    size_t n = !m ? e->n : (m == 1 ? o->n : e->n + o->n);
    if (n_out) *n_out = n;
    if (n < (1 + 1)) return 0;
    u128_t vy = 0, vx = 0, num = 0;
    for (size_t a = 0; a < f; a++) { u128_t s = apx_v(e->sy, o->sy, a, m), p1 = (u128_t)n * apx_v(e->syy, o->syy, a, m), p2 = s * s; if (p1 > p2) vy += p1 - p2; }
    for (size_t b = 0; b < t; b++) { u128_t s = apx_v(e->sx, o->sx, b, m), p1 = (u128_t)n * apx_v(e->sxx, o->sxx, b, m), p2 = s * s; if (p1 > p2) vx += p1 - p2; }
    if (!vy || !vx) return 0;
    size_t cap = apx_cap(), py = u128_places(vy), px = u128_places(vx);
    size_t st = (py > cap ? py - cap : 0) + (px > cap ? px - cap : 0), cs = st >> 1;
    u128_t den = ((vy >> (py > cap ? py - cap : 0)) * (vx >> (px > cap ? px - cap : 0))) << (st & 1);
    for (size_t a = 0; a < f; a++) for (size_t b = 0; b < t; b++) {
        u128_t p1 = (u128_t)n * apx_v(e->syx, o->syx, a * t + b, m), p2 = apx_v(e->sy, o->sy, a, m) * apx_v(e->sx, o->sx, b, m);
        u128_t c = (p1 > p2 ? p1 - p2 : p2 - p1) >> cs;
        num += c * c;
    }
    size_t one = (size_t)1 << HOLD_FRACTION;
    return (!den || num >= den) ? (den ? one : 0) : (size_t)((num << HOLD_FRACTION) / den);
}
static bool apx_split_ok(const ApproxLag *l, size_t f, size_t t) {
    const ApproxHalf *e = l->h, *o = l->h + 1;
    if (e->n < f + t || o->n < f + t) return false;
    u128_t me = 0, mo = 0, ne = 0, no = 0, same = 0, opp = 0;
    for (size_t a = 0; a < f; a++) for (size_t b = 0; b < t; b++) {
        u128_t ep1 = (u128_t)e->n * e->syx[a * t + b], ep2 = e->sy[a] * e->sx[b], ce = ep1 > ep2 ? ep1 - ep2 : ep2 - ep1;
        u128_t op1 = (u128_t)o->n * o->syx[a * t + b], op2 = o->sy[a] * o->sx[b], co = op1 > op2 ? op1 - op2 : op2 - op1;
        if (ce > me) me = ce; if (co > mo) mo = co;
    }
    size_t cap = apx_cap(), se = u128_places(me) > cap ? u128_places(me) - cap : 0, so = u128_places(mo) > cap ? u128_places(mo) - cap : 0;
    for (size_t a = 0; a < f; a++) for (size_t b = 0; b < t; b++) {
        u128_t ep1 = (u128_t)e->n * e->syx[a * t + b], ep2 = e->sy[a] * e->sx[b], ce = (ep1 > ep2 ? ep1 - ep2 : ep2 - ep1) >> se;
        u128_t op1 = (u128_t)o->n * o->syx[a * t + b], op2 = o->sy[a] * o->sx[b], co = (op1 > op2 ? op1 - op2 : op2 - op1) >> so;
        ne += ce * ce, no += co * co;
        if ((ep1 >= ep2) == (op1 >= op2)) same += ce * co; else opp += ce * co;
    }
    if (!ne || !no || same <= opp) return false;
    u128_t hi = ne > no ? ne : no;
    size_t ncap = SPAN_PLACES - APX_SPLIT_HEADROOM, sn = u128_places(hi) > ncap ? u128_places(hi) - ncap : 0;
    u128_t ds = (same - opp) >> sn;
    return ((ds * ds) << (1 + 1)) >= (ne >> sn) * (no >> sn);
}
static void apx_build_map(const ApproxLag *l, size_t f, size_t t, Ratio dly, size_t n, size_t sc, ApproxMap *out) {
    const ApproxHalf *e = l->h, *o = l->h + 1;
    u128_t vx = 0, mc = 0;
    for (size_t b = 0; b < t; b++) { u128_t s = e->sx[b] + o->sx[b], p1 = (u128_t)n * (e->sxx[b] + o->sxx[b]), p2 = s * s; if (p1 > p2) vx += p1 - p2; }
    for (size_t a = 0; a < f; a++) for (size_t b = 0; b < t; b++) {
        u128_t p1 = (u128_t)n * (e->syx[a * t + b] + o->syx[a * t + b]), p2 = (e->sy[a] + o->sy[a]) * (e->sx[b] + o->sx[b]);
        u128_t c = p1 > p2 ? p1 - p2 : p2 - p1;
        if (c > mc) mc = c;
    }
    size_t bp = u128_places(mc) + l->sh_y, bx = u128_places(vx) + l->sh_x, mx = bp > bx ? bp : bx, lim = SPAN_PLACES - 1, ws = mx > lim ? mx - lim : 0;
    *out = (ApproxMap){ .from = f, .to = t, .n_obs = n, .score_q16 = sc, .delay = dly, .sealed = true,
        .pos_w = nought(f * t, sizeof(size_t)), .neg_w = nought(f * t, sizeof(size_t)),
        .mu_y = nought(f, sizeof(size_t)), .mu_x = nought(t, sizeof(size_t)) };
    u128_t vxs = l->sh_x >= ws ? (vx << (l->sh_x - ws)) : (vx >> (ws - l->sh_x));
    out->var_x_sum = vxs ? (size_t)vxs : 1;
    for (size_t a = 0; a < f; a++) out->mu_y[a] = (size_t)(((e->sy[a] + o->sy[a]) / n) << l->sh_y);
    for (size_t b = 0; b < t; b++) out->mu_x[b] = (size_t)(((e->sx[b] + o->sx[b]) / n) << l->sh_x);
    for (size_t a = 0; a < f; a++) for (size_t b = 0; b < t; b++) {
        u128_t p1 = (u128_t)n * (e->syx[a * t + b] + o->syx[a * t + b]), p2 = (e->sy[a] + o->sy[a]) * (e->sx[b] + o->sx[b]);
        u128_t c = p1 > p2 ? p1 - p2 : p2 - p1, cs = l->sh_y >= ws ? (c << (l->sh_y - ws)) : (c >> (ws - l->sh_y));
        if (p1 >= p2) out->pos_w[a * t + b] = (size_t)cs; else out->neg_w[a * t + b] = (size_t)cs;
    }
}
static ApproxReg apx_eval(const Alignment *s, ApproxMap *out) {
    if (!s || !s->apx_n || !s->from || !s->to) return (ApproxReg){0};
    size_t f = s->from, t = s->to, min_n = (f + t) << (1 + 1), best = NONE, bsc = 0, bn = 0, m = 0;
    size_t *sc = nought(s->apx_n, sizeof *sc), *ns = nought(s->apx_n, sizeof *ns), *oth = nought(s->apx_n, sizeof *oth);
    for (size_t i = 0; i < s->apx_n; i++) {
        sc[i] = apx_score(s->apx + i, f, t, 1 + 1, ns + i);
        if (ns[i] >= min_n && (best == NONE || sc[i] > bsc)) best = i, bsc = sc[i], bn = ns[i];
    }
    ApproxReg reg = {.from = f, .to = t};
    size_t wait_idx = s->apx_n > APX_WAIT_IDX ? APX_WAIT_IDX : (s->apx_n - 1);
    if (best == NONE || s->apx_n < ((1 + 1) << 1) + 1 || ns[wait_idx] < min_n) { free(sc), free(ns), free(oth); return reg; }
    for (size_t i = 0; i < s->apx_n; i++) if (i != best && ns[i] >= (min_n >> 1)) oth[m++] = sc[i];
    for (size_t i = 1; i < m; i++) { size_t v = oth[i], j = i; while (j && oth[j - 1] > v) oth[j] = oth[j - 1], j--; oth[j] = v; }
    size_t bg = !m ? 0 : ((m & 1) ? oth[m >> 1] : ((oth[(m >> 1) - 1] + oth[m >> 1]) >> 1));
    size_t prat = bg ? (size_t)(((u128_t)bsc << HOLD_FRACTION) / bg) : (bsc ? ((size_t)1 << (HOLD_FRACTION + APX_ZERO_BG_SH)) : 0);
    reg = (ApproxReg){delay(best), bsc, prat, bn, f, t, false};
    size_t na = 0, nb = 0, sca = apx_score(s->apx + best, f, t, 0, &na), scb = apx_score(s->apx + best, f, t, 1, &nb);
    size_t hf = (size_t)1 << (HOLD_FRACTION + (1 + 1)), fl = hf * (1 + (1 << 1));
    if (m >= (1 + 1) && bsc > bg && bsc >= (bg << 1) && (u128_t)bsc * bn > fl &&
        (u128_t)sca * na > hf && (u128_t)scb * nb > hf && apx_split_ok(s->apx + best, f, t)) {
        reg.sealed = true;
        if (out) apx_build_map(s->apx + best, f, t, reg.delay, bn, bsc, out);
    }
    free(sc), free(ns), free(oth);
    return reg;
}
ApproxReg alignment_read_approx(const Alignment *s) { return apx_eval(s, NULL); }
bool alignment_take_approx(Alignment *s, ApproxMap *out) { if (!apx_eval(s, out).sealed) return false; alignment_free(s); return true; }
void approx_map_free(ApproxMap *m) { if (!m) return; free(m->pos_w), free(m->neg_w), free(m->mu_y), free(m->mu_x); *m = (ApproxMap){0}; }
void approx_map_project(const ApproxMap *m, const size_t *x, size_t *y_pos, size_t *y_neg) {
    if (!m || !y_pos || !y_neg) return;
    if (!m->sealed || !m->var_x_sum || !x) { memset(y_pos, 0, m->from * sizeof *y_pos), memset(y_neg, 0, m->from * sizeof *y_neg); return; }
    size_t f = m->from, t = m->to, vx = m->var_x_sum;
    for (size_t a = 0; a < f; a++) {
        u128_t p = 0, n = 0, half = vx >> 1, my = m->mu_y[a];
        const size_t *pw = m->pos_w + a * t, *nw = m->neg_w + a * t;
        for (size_t b = 0; b < t; b++) {
            bool pos = x[b] >= m->mu_x[b];
            size_t dx = pos ? x[b] - m->mu_x[b] : m->mu_x[b] - x[b];
            if (!dx) continue;
            u128_t dp = (u128_t)pw[b] * dx, dn = (u128_t)nw[b] * dx;
            if (pos) p += dp, n += dn; else p += dn, n += dp;
        }
        if (p >= n) y_pos[a] = (size_t)(my + ((p - n) * t + half) / vx), y_neg[a] = 0;
        else { u128_t dv = ((n - p) * t + half) / vx; y_pos[a] = my >= dv ? (size_t)(my - dv) : 0; y_neg[a] = my >= dv ? 0 : (size_t)(dv - my); }
    }
}
void alignment_free(Alignment *s) {
    retire(s);
    for (size_t i = 0; i < s->apx_n; i++) apx_half_free(&s->apx[i].h[0]), apx_half_free(&s->apx[i].h[1]);
    free(s->apx), corroboration_free(&s->proof), relation_free(&s->space), free(s->lag), free(s->tail), free(s->pending);
    *s = (Alignment){0};
}

/* A repeated pair that projects to zero says nothing about the shared
 * directions. In particular padding does not count as confirmation. */
static bool contact(const Relation *r, const size_t *x) {
    bool any = false;
    for (size_t j = 0; j < r->to; j++) any |= x[j] != 0;
    if (!any || !r->lost) return any;
    Pair *q = nought(r->to,sizeof *q);
    if (!relation_read(r,NULL,x,q)) refuse("an undefined projection");
    any = false;
    for (size_t j = 0; j < r->to; j++) {
        any |= q[j].fore.n || q[j].back.n;
        pair_free(q+j);
    }
    free(q);
    return any;
}

static void compare(Offset *o, const size_t *y, const size_t *x) {
    Relation *r = &o->joint;
    o->confirmed = false;
    if (r->rank == r->width) return;
    size_t zero = 0, lost = r->lost;
    if (o->output.rank < r->to) (void)relation_hear(&o->output,x,&zero);
    if (relation_hear(r,y,x)) {
        /* An input we could already read acquired another compatible
         * output. The previous reading was too specific. */
        if (r->lost != lost) o->supported = 0, o->refuted++;
        o->common = o->output.rank - r->lost;
    } else if (o->common && contact(r,x)) o->supported++, o->confirmed = true;
}

static Ratio delay(size_t i) {
    size_t lag = (i+1) >> 1;
    return i&1 ? (Ratio){lag,0} : (Ratio){0,lag};
}

static size_t elected(const Alignment *s) {
    size_t best = NONE, rank = 0;
    for (size_t i = 0; i < s->n; i++) {
        const Offset *o = s->lag+i;
        size_t paid = (hold_places(s->ticks)+hold_places(((i+1)>>1)+1)) << 1;
        if (!o->common || o->supported <= o->refuted || o->supported - o->refuted <= paid) continue;
        if (o->common > rank) best = i, rank = o->common;
        else if (o->common == rank) best = NONE;
    }
    return best;
}
Registration alignment_read(const Alignment *s) {
    size_t best = elected(s);
    if (best == NONE || !s->issued) return (Registration){0};
    const Offset *o = s->lag+best;
    return (Registration){&s->space,delay(best),o->common,o->supported,o->refuted,&o->joint};
}
bool alignment_take(Alignment *s, Relation *out) {
    Registration a = alignment_read(s);
    if (!a.span) return false;
    *out = s->space, s->space = (Relation){0}, relation_seal(out), alignment_free(s);
    return true;
}

void alignment_hear(Alignment *s, const size_t *y, const size_t *x) {
    size_t was = elected(s);
    s->ticks = hold_sum(s->ticks,1,"an alignment clock");
    size_t h = hold_places(s->ticks), count = ((s->have < h-1 ? s->have : h-1) << 1) + 1;
    s->lag = room_for(s->lag,&s->cap,count,sizeof *s->lag);
    s->apx = room_for(s->apx,&s->apx_cap,count,sizeof *s->apx);
    while (s->apx_n < count) {
        ApproxLag *l = s->apx+s->apx_n++;
        *l = (ApproxLag){0};
        apx_half_init(&l->h[0],s->from,s->to), apx_half_init(&l->h[1],s->from,s->to);
    }
    while (s->n < count) {
        Offset *o = s->lag+s->n++;
        *o = (Offset){0};
        relation_init(&o->joint,s->from,s->to);
        relation_init(&o->output,s->to,1);
    }
    bool any = false;
    for (size_t i = 0; i < count; i++) {
        Offset *o = s->lag+i;
        Ratio lag = delay(i);
        size_t before = o->refuted;
        const size_t *uy = lag.down ? s->tail+(lag.down-1)*s->width : y;
        const size_t *vx = lag.up ? s->tail+(lag.up-1)*s->width+s->from : x;
        compare(o,uy,vx);
        apx_hear(s->apx+i,s->from,s->to,uy,vx);
        if (was == i && o->refuted != before) s->dropped = s->ticks;
        any |= o->common != 0;
    }
    size_t best = elected(s);
    /* An offset can become right after an entire interval of false
     * pairings. No part of that earlier history can be promoted on its
     * new authority. Keep just one interval of the elected pairs. */
    size_t key = best == NONE ? 0 : best+1;
    if (s->elected != key) s->elected = key, s->waiting = 0;
    if (best != NONE) {
        if (s->lag[best].confirmed) s->dropped = 0, s->issued = true;
        Ratio lag = delay(best);
        size_t terms = hold_product(h*h,s->width,"a confirmed interval");
        s->pending = room_for(s->pending,&s->reserved,terms,sizeof *s->pending);
        if (s->waiting == terms) {
            if (s->witnessed) corroborate(&s->proof,&s->space,s->pending,s->pending+s->from);
            else (void)relation_hear(&s->space,s->pending,s->pending+s->from);
            s->waiting -= s->width;
            memmove(s->pending,s->pending+s->width,s->waiting*sizeof *s->pending);
        }
        const size_t *u = lag.down ? s->tail+(lag.down-1)*s->width : y;
        const size_t *v = lag.up ? s->tail+(lag.up-1)*s->width+s->from : x;
        memcpy(s->pending+s->waiting,u,s->from*sizeof *u);
        memcpy(s->pending+s->waiting+s->from,v,s->to*sizeof *v);
        s->waiting += s->width;
    }
    if (s->issued && (!any || (s->dropped && s->ticks-s->dropped >= h*h))) {
        /* No shared directions remain, or an invalidated clock could
         * not earn its way back in a whole interval. Retire the clocks
         * while keeping the spatial span they actually established. */
        retire(s);
        s->starts++;
        return;
    }
    size_t length = hold_product(h,s->width,"a clock history");
    s->tail = room_for(s->tail,&s->room,length,sizeof *s->tail);
    if (s->have < h) s->have++;
    memmove(s->tail+s->width,s->tail,(s->have-1)*s->width*sizeof *x);
    memcpy(s->tail,y,s->from*sizeof *y);
    memcpy(s->tail+s->from,x,s->to*sizeof *x);
}
