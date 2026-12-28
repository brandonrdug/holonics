/* A directed interface on the units of the current retained
 * intervals. Opposite sides use the very same observed edges.
 * No link joins the ends of adjacent storage places. */
#include "hold/hold.h"

#include <stdbit.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 Wide;

size_t contact_degree(ContactCounts a) {
    return a.total ? (size_t)((Wide)a.total*a.total/a.squares) : 0;
}

static void contact(ContactCounts *a, size_t count) {
    a->total = hold_sum(a->total,count,"neighbouring units");
    a->squares = hold_sum(a->squares,hold_product(count,count,"equal exits"),"the equal pairs");
    if (count > a->most) a->most = count;
}

/* Compare an edge to the mean count seen on a crossing. Keep it
 * inside the same passage only when that strict preference outlives
 * removal of any one observation. A repeated sole exit has no rival. */
bool contact_kept(ContactCounts a, size_t count) {
    if (!count || count > a.total || a.total <= 1) return false;
    if (count == a.total) return true;
    size_t loss = a.total-count > count-1 ? a.total-count : count-1;
    return (Wide)count*a.total > (Wide)a.squares+loss;
}

/* An arrival fan remains wider than the departure fan after
 * losing at most one on each side. For a lost edge of count x
 * the denominator becomes S-x-(x-1). The narrowest arrival is
 * bounded using x=1, the widest departure using the actual peak.
 * Cross-multiply without rounding either effective degree. */
static bool wider(size_t x, size_t sx, size_t y, size_t sy) {
    return (Wide)x*x*sy > (Wide)y*y*sx;
}

bool contact_converges(ContactCounts in, ContactCounts out) {
    size_t x = in.total, y = out.total, a = in.squares, b = out.squares;
    if (x <= 1 || y <= 1) return false;
    size_t c = b-out.most-(out.most-1);
    return wider(x,a,y,b) && wider(x-1,a-1,y,b) &&
           wider(x,a,y-1,c) && wider(x-1,a-1,y-1,c);
}

void interfaces_free(Interfaces *v) {
    free(v->joint), free(v->lock), free(v->first), bf_free(&v->start);
    *v = (Interfaces){0};
}

/* Leave out the crossing that is being predicted. On a repeated
 * edge the column continues to be represented, less this one
 * observation. The sole visit to an exit removes the whole column
 * from the set. Compare hits with that reduced population. */
void contact_rates(Junction *j, size_t population, size_t occupied, size_t repeated, size_t unique) {
    size_t unit = (size_t)1<<HOLD_FRACTION, n = j->out.total;
    j->accepted = j->refused = unit;
    if (n <= 1) return;
    size_t gross = hold_product(n,occupied,"a role's occupied cells");
    if (n > population || occupied > population || repeated > n ||
        repeated>gross || unique>gross-repeated) refuse("a role outside its population");
    size_t expected = gross-repeated-unique;
    size_t actual = hold_product(repeated,population-1,"a role's returns");
    size_t whole = hold_product(n,population-1,"a role's alternatives");
    if (actual <= expected) return;
    j->accepted = (size_t)((Wide)(unit+unit)*actual/((Wide)actual+expected));
    j->refused = (size_t)((Wide)unit*((Wide)(whole-actual)+(whole-expected))/((Wide)(whole-expected)<<1));
}

bool hold_wall(const Hold *h, size_t left, size_t right) {
    const Interfaces *v = &h->past.sides;
    if (!v->joint || left >= h->n_sym || right >= h->n_sym) return true;
    const Junction *a = v->joint+left, *b = v->joint+right;
    if (!a->out.total) return true;
    if (!(a->bit && !b->bit) && !(b->bit && b->converges)) return false;
    for (size_t i = 0; i < a->locked; i++)
        if (v->lock[a->offset+i] == right) return false;
    return true;
}

static const size_t *units(const Hold *h, size_t p) {
    return p == h->here ? h->seq : h->place[p].seq;
}

/* A column for each of the widest junctions that a span can
 * distinguish. Populate both masks from scratch after assigning
 * the columns. A bit never outlives the meaning of its address. */
static void flanks(Hold *h) {
    const Crossings *a = &h->past;
    Junction *all = a->sides.joint;
    size_t id[SPAN_PLACES], key[SPAN_PLACES], n = 0;
    for (size_t u = 0; u < h->n_sym; u++) {
        Junction *j = all+u;
        size_t count = a->start[u+1]-a->start[u];
        if (count <= 1 || !j->in.total || !j->out.total) continue;
        size_t width = contact_degree(j->in)+contact_degree(j->out);
        size_t value = hold_product(width,hold_lg(count),"the width of a junction");
        if (n == SPAN_PLACES && key[n-1] >= value) continue;
        if (n < SPAN_PLACES) n++;
        size_t k = n-1;
        while (k && key[k-1] < value) key[k] = key[k-1], id[k] = id[k-1], k--;
        key[k] = value, id[k] = u;
    }
    h->past.sides.active = n;
    for (size_t j = 0; j < n; j++) {
        size_t u = id[j];
        span bit = all[u].bit = (span)1 << j;
        all[u].converges = contact_converges(all[u].in,all[u].out);
        for (size_t i = a->start[u]; i < a->start[u+1]; i++) {
            size_t p = a->at[i]/a->stride, t = a->at[i]%a->stride;
            const size_t *s = units(h,p);
            if (t) all[s[t-1]].right |= bit;
            if (t+1 < a->length[p]) all[s[t+1]].left |= bit;
        }
    }
}

void hold_interfaces(Hold *h) {
    Crossings *a = &h->past;
    Interfaces *v = &a->sides;
    size_t S = h->n_sym;
    if (v->joint || !a->start || !h->span || !S) return;
    if (hold_places(a->start[S]) > SPAN_PLACES >> 1) return;
    v->joint = nought(S,sizeof *v->joint);
    size_t *count = nought(S,sizeof *count), *list = nought(S,sizeof *list);
    for (size_t u = 0; u < S; u++) {
        Junction *j = v->joint+u;
        size_t n = 0;
        for (size_t i = a->start[u]; i < a->start[u+1]; i++) {
            size_t p = a->at[i]/a->stride, t = a->at[i]%a->stride;
            if (t+1 == a->length[p]) continue;
            size_t x = units(h,p)[t+1];
            if (!count[x]++) list[n++] = x;
        }
        size_t occupied = 0, unique = 0, repeated = 0;
        for (size_t i = 0; i < n; i++) {
            size_t x = list[i];
            size_t population = a->start[x+1]-a->start[x];
            occupied += population;
            if (count[x] == 1) unique += population;
            else repeated += count[x];
            contact(&j->out,count[x]), contact(&v->joint[x].in,count[x]);
        }
        contact_rates(j,a->start[S],occupied,repeated,unique);
        j->offset = v->n;
        for (size_t i = 0; i < n; i++) {
            size_t x = list[i];
            if (contact_kept(j->out,count[x])) {
                v->lock = room_for(v->lock,&v->cap,v->n+1,sizeof *v->lock);
                v->lock[v->n++] = x;
            }
            count[x] = 0;
        }
        j->locked = v->n-j->offset;
        v->pairs += n;
    }
    free(count), free(list);
    flanks(h);
    v->first = nought(a->places+1,sizeof *v->first);
    for (size_t p = 0; p < a->places; p++) {
        const size_t *seq = units(h,p);
        size_t lo = v->first[p], start = 0;
        v->first[p+1] = lo+a->length[p];
        for (size_t i = 0; i < a->length[p]; i++)
            if (!i || i-start == h->span || hold_wall(h,seq[i-1],seq[i])) {
                bf_set(&v->start,lo+i);
                start = i, v->passages++;
            }
    }
}

void phrase_free(Phrase *p) {
    free(p->which), free(p->query), free(p->word);
    *p = (Phrase){0};
}

/* The left and right encounters name an approximate role. Demand
 * agreement on both flanks and more shared than unshared encounters.
 * Only closed historical occurrences determine these sets. */
static bool compatible(const Hold *h, size_t x, size_t y) {
    if (x >= h->n_sym || y >= h->n_sym) return false;
    const Junction *a = h->past.sides.joint+x, *b = h->past.sides.joint+y;
    if (a->bit || b->bit) return false;
    span l = a->left & b->left, r = a->right & b->right;
    return l && r && stdc_count_ones(l)+stdc_count_ones(r) >
        stdc_count_ones(a->left^b->left)+stdc_count_ones(a->right^b->right);
}

static void offer(Phrase *p, size_t site, size_t unit) {
    if (unit >= p->which_cap) return;
    if (!p->which[unit]) {
        p->word = room_for(p->word,&p->cap,p->n+1,sizeof *p->word);
        p->word[p->n++] = (Continuation){.unit=unit,.last=NONE};
        p->which[unit] = p->n;
    }
    Continuation *v = p->word+(p->which[unit]-1);
    if (v->last != site) v->last = site, v->here = 0;
    size_t other = v->count-v->here;
    v->pairs += other+other;
    v->count++, v->here++, p->matched++;
}

/* At a possible boundary the next symbol is still unknown. Do
 * not make the existence of a wall *after* the recorded prefix
 * a condition of admission. Both a restart and a continuation
 * have to pay their part of the same question. */
void hold_phrase(const Hold *h, Phrase *p, const size_t *recent, size_t n, size_t next) {
    const Crossings *a = &h->past;
    const Interfaces *v = &a->sides;
    if (!v->joint) return;
    for (size_t i = 0; i < p->n; i++)
        if (p->word[i].unit < p->which_cap) p->which[p->word[i].unit] = 0;
    p->n = p->matched = p->depth = 0;
    if (!n || !h->span) return;
    p->query = nought_for(p->query, &p->query_cap, h->span, sizeof *p->query);
    size_t i = n + (next != NONE), k = 0;
    while (i && k < h->span) {
        --i;
        size_t x = i == n ? next : recent[i];
        if (x >= h->n_sym || (k && hold_wall(h,x,p->query[k-1]))) break;
        p->query[k++] = x;
    }
    if (k <= 1) return;
    size_t pick = 0, least = a->start[h->n_sym]/h->span;
    for (size_t j = 0; j < k; j++) {
        size_t u = p->query[j], hits = a->start[u+1]-a->start[u];
        if (hits && hits < least) pick = j, least = hits;
    }
    if (least == a->start[h->n_sym]/h->span) return;
    p->which = nought_for(p->which, &p->which_cap, h->n_sym, sizeof *p->which);
    p->depth = k;
    size_t u = p->query[pick];
    for (size_t j = a->start[u]; j < a->start[u+1]; j++) {
        size_t pos = a->at[j], site = pos/a->stride, stop = pos%a->stride+pick+1;
        if (stop < k || stop >= a->length[site]) continue;
        size_t base = v->first[site]+stop-k;
        if (!bf_has(&v->start,base)) continue;
        const size_t *z = units(h,site)+(stop-k);
        size_t m = 0;
        bool changed = false;
        for (; m < k; m++) {
            if (m && bf_has(&v->start,base+m)) break;
            size_t x = p->query[k-m-1], y = z[m];
            if (x == y) continue;
            if (changed || !compatible(h,x,y)) break;
            changed = true;
        }
        if (m == k) offer(p,site,z[k]);
    }
}
