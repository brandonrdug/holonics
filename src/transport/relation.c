/* A reduced basis on paired charts, with a common positive denominator.
 * Each pivot sees its own row at unit strength and every other row at
 * zero. Pivots in the second chart span exactly the lost directions. */
#include "transport/relation.h"
#include <stdlib.h>

static const Count *mass(const Pair *a) { return a->back.n ? &a->back : &a->fore; }
static void reverse(Pair *v) { Count c = v->fore; v->fore = v->back; v->back = c; }
static void contract(Pair *a) {
    if (!a->fore.n || !a->back.n) return;
    Count heat = {0};
    pair_meet(a,&heat);
    count_free(&heat);
}

static void add_product(Pair *a, const Pair *b, const Count *weight, bool invert) {
    if (!weight->n || !mass(b)->n) return;
    Count *out = (b->back.n != 0) != invert ? &a->back : &a->fore, term = {0};
    count_multiply(&term,mass(b),weight);
    count_add(out,out,&term);
    count_free(&term);
}

static void exact(Count *a, const Count *unit) {
    if (!a->n || (unit->n == 1 && unit->limb[0] == 1)) return;
    Count b = {0};
    count_divide(a,&b,a,unit);
    if (b.n) refuse("an inexact pivot");
    count_free(&b);
}

static void release(Pair *row, size_t n) {
    for (size_t j = 0; j < n; j++) pair_free(row+j);
    free(row);
}

void relation_init(Relation *r, size_t from, size_t to) {
    if (!from || !to) refuse("a relation without two charts");
    *r = (Relation){.from=from,.to=to,.width=hold_sum(from,to,"two charts")};
    count_of(&r->unit,1);
}

void relation_free(Relation *r) {
    for (size_t i = 0; i < r->rank; i++) release(r->row[i],r->width);
    free(r->row), free(r->pivot), free(r->small);
    count_free(&r->unit);
    *r = (Relation){0};
}

static size_t coordinate(const Relation *r, const size_t *y, const size_t *x, size_t j) {
    return j < r->from ? (y ? y[j] : 0) : x ? x[j-r->from] : 0;
}

/* d (y,x) minus the already represented contribution. An absent side
 * contributes zero, including in all the tests of its pivots. */
static Pair *residual(const Relation *r, const size_t *y, const size_t *x) {
    Pair *z = nought(r->width,sizeof *z);
    Count k = {0};
    for (size_t j = 0; j < r->width; j++) {
        count_of(&k,coordinate(r,y,x,j));
        if (k.n) count_multiply(&z[j].fore,&k,&r->unit);
    }
    for (size_t i = 0; i < r->rank; i++) {
        count_of(&k,coordinate(r,y,x,r->pivot[i]));
        if (k.n) for (size_t j = 0; j < r->width; j++) add_product(z+j,r->row[i]+j,&k,true);
    }
    count_free(&k);
    for (size_t j = 0; j < r->width; j++) contract(z+j);
    return z;
}

bool relation_hear(Relation *r, const size_t *y, const size_t *x) {
    if (!x || !y || r->sealed) refuse("a relation needs a pair and an open chart");
    if (r->rank == r->width) return false;
    Pair *z = residual(r,y,x);
    size_t p = 0, n = r->width;
    while (p < n && !mass(z+p)->n) p++;
    if (p == n) { release(z,n); return false; }
    if (z[p].back.n) for (size_t j = 0; j < n; j++) reverse(z+j);
    /* Fraction-free elimination. The new unit is the magnitude of the
     * enlarged pivot minor. All old rows are changed in the same units.
     * An exact division here is checked even in the ordinary build. */
    const Count *next = &z[p].fore;
    for (size_t i = 0; i < r->rank; i++) {
        Pair *u = r->row[i];
        for (size_t j = 0; j < n; j++) {
            if (p == j) continue;
            Pair a = {0};
            add_product(&a,u+j,next,false);
            add_product(&a,z+j,mass(u+p),!u[p].back.n);
            contract(&a);
            exact(&a.fore,&r->unit), exact(&a.back,&r->unit);
            pair_free(u+j), u[j] = a;
        }
        pair_free(u+p);
    }
    count_copy(&r->unit,next);
    if (r->rank == r->room) {
        r->room = room_past(r->rank+1);
        r->row = resized(r->row,r->room,sizeof *r->row);
        r->pivot = resized(r->pivot,r->room,sizeof *r->pivot);
    }
    r->row[r->rank] = z, r->pivot[r->rank++] = p, r->lost += p >= r->from;
    return true;
}

bool relation_read(const Relation *r, const size_t *y, const size_t *x, Pair *out) {
    if ((!x) == (!y)) refuse("read one chart at a time");
    Pair *z = residual(r,y,x);
    for (size_t j = 0; j < r->from; j++) if (mass(z+j)->n) {
        release(z,r->width);
        return false;
    }
    for (size_t j = 0; j < r->to; j++) {
        out[j] = z[r->from+j];
        if (y) reverse(out+j);
    }
    /* The output pairs are now owned by the reader. */
    release(z,r->from);
    return true;
}

bool relation_contains(const Relation *r, const size_t *y, const size_t *x) {
    if (!y || !x) refuse("a pair across two charts");
    Pair *z = residual(r,y,x);
    bool in = true;
    for (size_t j = 0; j < r->width && in; j++) in = !mass(z+j)->n;
    release(z,r->width);
    return in;
}

static bool same_class(const Pair *a, const Pair *b, size_t n) {
    for (size_t i = 0; i < n; i++)
        if (count_order(&a[i].fore,&b[i].fore) != SAME || count_order(&a[i].back,&b[i].back) != SAME) return false;
    return true;
}

/* A pivot representative can be signed and fractional even when
 * exactly one observed name belongs to its class. Compare the
 * projections in the same units, before releasing to ports. */
size_t relation_label(const Relation *r, const size_t *y) {
    size_t n = r->to, label = NONE;
    Pair *want = nought(n,sizeof *want);
    if (!relation_read(r,y,NULL,want)) { free(want); return NONE; }
    size_t *x = nought(n,sizeof *x), all = hold_product(n,n,"a chart of names");
    Pair *chart = nought(all,sizeof *chart);
    for (size_t i = 0; i < n; i++) {
        Pair *v = chart+i*n;
        x[i] = 1;
        if (!relation_read(r,NULL,x,v)) refuse("an unprojectable name");
        x[i] = 0;
        for (size_t j = 0; j < i; j++) if (same_class(chart+j*n,v,n)) {
            label = NONE;
            goto done;
        }
        if (same_class(want,v,n)) label = i;
    }
done:
    release(chart,all), release(want,n), free(x);
    return label;
}

bool relation_preserves(const Relation *r, const Ratio *form) {
    for (size_t i = 0; i < r->rank; i++) if (r->pivot[i] >= r->from) {
        Pair z = {0};
        Count k = {0};
        for (size_t j = 0; j < r->to; j++) {
            const Pair *x = r->row[i]+r->from+j;
            count_of(&k,form[j].up), add_product(&z,x,&k,false);
            count_of(&k,form[j].down), add_product(&z,x,&k,true);
        }
        count_free(&k);
        bool zero = count_order(&z.fore,&z.back) == SAME;
        pair_free(&z);
        if (!zero) return false;
    }
    return true;
}

/* Cancel the scale shared by the pivot minor and all its replacements.
 * Before closure it is needed by the next elimination. */
static void common_factor(Count *a, const Count *b) {
    if (!b->n || count_order(a,b) == SAME) return;
    Count d = {0}, q = {0};
    count_copy(&d,b);
    while (d.n) {
        count_divide(&q,a,a,&d);
        Count tmp = *a; *a = d; d = tmp;
    }
    count_free(&d), count_free(&q);
}

static size_t low(const Count *x) { return x->n ? x->limb[0] : 0; }

void relation_seal(Relation *r) {
    if (r->sealed) return;
    r->sealed = true;
    Count g = {0};
    count_copy(&g,&r->unit);
    for (size_t i = 0; i < r->rank && count_width(&g) > 1; i++)
        for (size_t j = 0; j < r->width; j++) common_factor(&g,mass(r->row[i]+j));
    exact(&r->unit,&g);
    bool fits = r->unit.n == 1;
    for (size_t i = 0; i < r->rank; i++) for (size_t j = 0; j < r->width; j++) {
        Pair *p = r->row[i]+j;
        exact(&p->fore,&g), exact(&p->back,&g);
        fits &= mass(p)->n <= 1;
    }
    count_free(&g);
    if (!fits) return;
    r->small = nought(hold_product(r->rank,r->width,"a closed relation"),sizeof *r->small);
    for (size_t i = 0; i < r->rank; i++) for (size_t j = 0; j < r->width; j++) {
        const Pair *p = r->row[i]+j;
        r->small[i*r->width+j] = (Ratio){low(&p->fore),low(&p->back)};
    }
}

/* If a register is too short, repeat the read with growing counts.
 * No truncation or rounding even for a single coordinate. */
static bool fast(const Relation *r, const size_t *y, const size_t *x, size_t *out) {
    typedef unsigned __int128 Wide;
    size_t unit = low(&r->unit);
    for (size_t j = 0; j < r->width; j++) {
        Wide a = (Wide)coordinate(r,y,x,j)*unit, b = 0;
        for (size_t i = 0; i < r->rank; i++) {
            size_t u = coordinate(r,y,x,r->pivot[i]);
            Ratio t = r->small[i*r->width+j];
            if (ckd_add(&a,a,(Wide)u*t.down) || ckd_add(&b,b,(Wide)u*t.up)) return false;
        }
        if (j < r->from) {
            if (a != b) return false;
        } else {
            if (y) { Wide tmp = a; a = b; b = tmp; }
            if (a < b || (a-b)%unit || (a-b)/unit > SIZE_MAX) return false;
            out[j-r->from] = (size_t)((a-b)/unit);
        }
    }
    return true;
}

bool relation_ports(const Relation *r, const size_t *y, const size_t *x, size_t *out) {
    if ((!x) == (!y)) refuse("release one chart at a time");
    if (r->small && fast(r,y,x,out)) return true;
    Pair *v = nought(r->to,sizeof *v);
    bool valid = relation_read(r,y,x,v);
    Count q = {0}, rest = {0};
    for (size_t i = 0; valid && i < r->to; i++) {
        count_divide(&q,&rest,&v[i].fore,&r->unit);
        valid = !v[i].back.n && !rest.n && q.n <= 1;
        if (valid) out[i] = low(&q);
    }
    release(v,r->to);
    count_free(&q), count_free(&rest);
    return valid;
}

/* Read the matrix in its material units. For an input represented over
 * d, the output is represented over d times the projector's unit. */
void orthogonal_read(const Orthogonal *p, const Pair *x, Pair *out) {
    size_t n = p->width;
    for (size_t j = 0; j < n; j++) {
        for (size_t i = 0; i < n; i++) {
            const Pair *a = p->matrix+j*n+i;
            add_product(out+j,a,&x[i].fore,false);
            add_product(out+j,a,&x[i].back,true);
        }
        contract(out+j);
    }
}

static void simplify(Pair *v, size_t n, Count *scale) {
    Count factor = {0};
    if (scale) count_copy(&factor,scale);
    for (size_t j = 0; j < n; j++) {
        if (!factor.n) count_copy(&factor,mass(v+j));
        else common_factor(&factor,mass(v+j));
        if (count_width(&factor) == 1) break;
    }
    if (!factor.n) refuse("a dependent lost direction");
    if (scale) exact(scale,&factor);
    for (size_t j = 0; j < n; j++)
        exact(&v[j].fore,&factor), exact(&v[j].back,&factor);
    count_free(&factor);
}

/* Remove one more direction from P. For any integral representative w
 * of P v, the new P is P - w w* / (w* w). Changing the order of the
 * generators does not change the subspace being projected onto. */
static void remove_axis(Orthogonal *p, const Pair *v) {
    size_t n = p->width;
    Pair *w = nought(n,sizeof *w);
    orthogonal_read(p,v,w);
    simplify(w,n,NULL);
    Count t = {0}, u = {0};
    for (size_t i = 0; i < n; i++) {
        count_multiply(&u,mass(w+i),mass(w+i));
        count_add(&t,&t,&u);
    }
    for (size_t i = 0; i < n; i++) {
        count_multiply(&u,mass(w+i),&p->unit);
        for (size_t j = 0; j < n; j++) {
            Pair *a = p->matrix+i*n+j, b = {0};
            add_product(&b,a,&t,false);
            add_product(&b,w+j,&u,!w[i].back.n);
            contract(&b);
            pair_free(a), *a = b;
        }
    }
    count_multiply(&p->unit,&p->unit,&t);
    simplify(p->matrix,n*n,&p->unit);
    release(w,n);
    count_free(&t), count_free(&u);
}

Orthogonal relation_normal(const Relation *r) {
    size_t n = r->to;
    Orthogonal p = {.width=n,.matrix=nought(hold_product(n,n,"a projector"),sizeof(Pair))};
    count_of(&p.unit,1);
    for (size_t i = 0; i < n; i++) count_of(&p.matrix[i*n+i].fore,1);
    for (size_t i = 0; i < r->rank; i++) if (r->pivot[i] >= r->from)
        remove_axis(&p,r->row[i]+r->from);
    return p;
}

void orthogonal_free(Orthogonal *p) {
    release(p->matrix,p->width*p->width);
    count_free(&p->unit);
    *p = (Orthogonal){0};
}

/* Put a distinct unit coordinate on each independent observation. A
 * dependent observation has a unique expansion on these coordinates.
 * Every basis member used with nonzero weight can now be reconstructed
 * without itself. Those unused by every expansion are still indispensable,
 * so nothing having a component there can be released by this rule. */
void corroborate(Corroboration *s, Relation *r, const size_t *y, const size_t *x) {
    size_t n = r->width;
    Relation *c = &s->coordinates;
    if (!c->width) {
        if (r->rank) refuse("a previous history without witnesses");
        s->from = r->from;
        relation_init(c,n,n);
    }
    if (s->from != r->from || c->from != n || !y || !x || r->sealed)
        refuse("a different calibration");
    if (r->rank == n) return;
    size_t *v = nought(n,sizeof *v);
    for (size_t j = 0; j < n; j++) v[j] = coordinate(r,y,x,j);
    Pair *weights = nought(n,sizeof *weights);
    if (relation_read(c,v,NULL,weights)) {
        for (size_t i = 0; i < c->rank; i++) if (s->pending[i] && mass(weights+i)->n) {
            size_t *a = s->pending[i];
            if (!relation_hear(r,a,a+r->from)) refuse("a redundant basis member");
            free(a), s->pending[i] = NULL;
        }
        free(v);
    } else {
        size_t at = c->rank;
        if (at >= n) refuse("a calibration beyond its dimension");
        size_t *tag = nought(n,sizeof *tag);
        tag[at] = 1;
        if (!relation_hear(c,v,tag) || c->lost) refuse("a dependent coordinate");
        free(tag);
        s->pending = room_for(s->pending,&s->room,at+1,sizeof *s->pending);
        s->pending[at] = v;
    }
    release(weights,n);
}

void corroboration_free(Corroboration *s) {
    for (size_t i = 0; i < s->coordinates.rank; i++) free(s->pending[i]);
    free(s->pending), relation_free(&s->coordinates);
    *s = (Corroboration){0};
}
