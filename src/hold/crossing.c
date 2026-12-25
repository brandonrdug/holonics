/* Conditional evidence on either side of a level-one unit. */
#include "hold/hold.h"
#include "holarchy/runs.h"
#include "planes/planes.h"
#include "transport/relation.h"
#include "transport/transport.h"

#include <stdbit.h>
#include <stdlib.h>
#include <string.h>

void hold_unindex(Hold *h) {
    interfaces_free(&h->past.sides);
    Locale *r = h->past.locale;
    if (r) {
        class_release(&r->units), class_release(&r->through);
        class_release(&r->edge), class_release(&r->end);
        free(r->distinct), free(r->total), free(r->row), free(r->edge_tot), free(r);
    }
    if (h->past.lap) {
        for (size_t k = 0; k < h->past.lap_cap; k++) free(h->past.lap[k].at);
        free(h->past.lap);
    }
    if (h->past.wait) {
        for (size_t u = 0; u < h->n_sym; u++) free(h->past.wait[u].at);
        free(h->past.wait);
    }
    free(h->past.at), free(h->past.start), free(h->past.length);
    h->past = (Crossings){0};
}

static const size_t *sequence(const Hold *h, size_t p) {
    return p == h->here ? h->seq : h->place[p].seq;
}

/* Compare complete units ending in the same marked cut. Leave
 * the final pair in place. No passage supplies a missing prefix
 * or a missing continuation from the passage next to it. */
static const size_t *aligned(const Hold *h, size_t b, size_t n, size_t last) {
    const Crossings *a = &h->past;
    size_t p = b/a->stride, end = b%a->stride+1;
    if (end < n || end+1 >= a->length[p]) return NULL;
    const size_t *v = sequence(h,p)+end-n;
    return v[n] == last ? v : NULL;
}

typedef struct {
    const size_t *v;
    size_t site, label, tail, seen;
    bool repeated, confirmed, conflict;
} Cell;

/* The span limits the distance to the marker. The distinct
 * coordinates come from all matching places. Each row has
 * one mark per changing slot, each with its own alphabet. */
typedef struct {
    Runs columns, cells;
    size_t *slot, *names, slots, width, labels, names_cap;
    Cell *cell;
    size_t n, cap;
} Frame;

static bool register_cell(Frame *f, size_t work, const size_t *v, size_t site, size_t value, size_t next) {
    size_t node = 0;
    for (size_t j = 0; j < f->slots; j++) {
        size_t i = f->slot[j], first = runs_child(&f->columns,0,i,NONE);
        size_t k = runs_child(&f->columns,first,v[i],NONE);
        if (f->columns.node[k].n == NONE) f->columns.node[k].n = f->width++;
        node = runs_child(&f->cells,node,v[i],NONE);
    }
    size_t label = 0;
    while (label < f->labels && f->names[label] != value) label++;
    if (label == f->labels) {
        f->names = room_for(f->names,&f->names_cap,f->labels+1,sizeof *f->names);
        f->names[f->labels++] = value;
    }
    /* Charge a square of coordinates for each pivot or cell,
     * whichever is more. Both counts can only increase. */
    size_t width = hold_sum(f->width,f->labels,"the charts of a frame");
    size_t cells = work/width/width;
    if (width > cells || f->n > cells) return false;
    size_t j = f->cells.node[node].n;
    if (j == NONE) {
        if (f->n == cells) return false;
        f->cell = room_for(f->cell,&f->cap,f->n+1,sizeof *f->cell);
        f->cells.node[node].n = j = f->n++;
        f->cell[j] = (Cell){.v=v,.site=site,.label=label,.tail=NONE};
    } else {
        if (f->cell[j].label != label) return false;
        if (f->cell[j].site != site) f->cell[j].repeated = true;
    }
    /* An end of recorded history is censored. A different observed
     * successor is evidence against a common end for this frame. */
    if (next != NONE) {
        Cell *c = f->cell+j;
        if (c->tail == NONE) c->tail = next, c->seen = site;
        if (c->tail != next) c->conflict = true;
        if (c->seen != site) c->confirmed = true;
    }
    return true;
}

static bool mark_slots(const Frame *f, const size_t *v, size_t *y) {
    memset(y,0,f->width*sizeof *y);
    for (size_t j = 0; j < f->slots; j++) {
        size_t i = f->slot[j], first = runs_find(&f->columns,0,i);
        size_t k = runs_find(&f->columns,first,v[i]);
        if (k == NONE) return false;
        y[f->columns.node[k].n] = 1;
    }
    return true;
}

/* Even if the output class is unique, a given slot may be
 * irrelevant. Require two changes of that slot alone, supported
 * in separate passages and giving different results. */
static bool needed(const Frame *f, const size_t *q) {
    for (size_t j = 0; j < f->slots; j++) {
        size_t first = NONE;
        bool changed = false;
        for (size_t k = 0; k < f->n && !changed; k++) {
            const Cell *c = f->cell+k;
            if (!c->repeated) continue;
            size_t i = 0;
            while (i < f->slots && (i == j || c->v[f->slot[i]] == q[f->slot[i]])) i++;
            if (i != f->slots) continue;
            if (first == NONE) first = c->label;
            else changed = first != c->label;
        }
        if (!changed) return false;
    }
    return true;
}

/* Separate all observed names in the full quotient. Require the
 * proposed pair in the smaller relation that remains after losing
 * one entire passage and any one distinct cell. The other pairs
 * in that relation are themselves correct leave-one-cell-out
 * readings. Count each of them once, however often repeated. */
static Completion missing(const Frame *f, const size_t *q) {
    Completion answer = {0};
    if (f->labels <= 1 || !needed(f,q)) return answer;
    Relation all, kept;
    Corroboration proof = {0};
    relation_init(&all,f->width,f->labels);
    relation_init(&kept,f->width,f->labels);
    size_t *y = nought(f->width,sizeof *y), *x = nought(f->labels,sizeof *x);
    for (size_t j = 0; j < f->n; j++) {
        const Cell *c = f->cell+j;
        if (!mark_slots(f,c->v,y)) refuse("a missing column");
        x[c->label] = 1;
        relation_hear(&all,y,x);
        if (c->repeated) corroborate(&proof,&kept,y,x);
        x[c->label] = 0;
    }
    size_t k = kept.rank && mark_slots(f,q,y) ? relation_label(&all,y) : NONE;
    if (k != NONE) {
        x[k] = 1;
        if (relation_contains(&kept,y,x)) {
            answer.unit = f->names[k];
            size_t tail = NONE;
            bool conflict = false;
            x[k] = 0;
            for (size_t j = 0; j < f->n; j++) {
                const Cell *c = f->cell+j;
                if (!c->repeated) continue;
                if (!mark_slots(f,c->v,y)) refuse("a missing test column");
                x[c->label] = 1;
                if (relation_contains(&kept,y,x)) {
                    answer.tests++;
                    if (tail == NONE) tail = c->tail;
                    conflict |= c->conflict || (c->tail != NONE && c->tail != tail);
                    answer.endings += c->confirmed;
                }
                x[c->label] = 0;
            }
            if (conflict) answer.endings = 0;
            answer.boundary = tail;
        }
    }
    free(y), free(x);
    corroboration_free(&proof), relation_free(&kept), relation_free(&all);
    return answer;
}

Completion hold_complete(const Hold *h, const size_t *q, size_t n, size_t last) {
    Completion answer = {0};
    const Crossings *a = &h->past;
    if (!a->start || n <= 1 || n >= h->span || last >= h->n_sym || q[n-1] >= h->n_sym) return answer;
    size_t lo = a->start[q[n-1]], hi = a->start[q[n-1]+1];
    if (hi-lo <= 1 || hi-lo > a->start[h->n_sym]/h->span) return answer;
    bool *varies = nought(n,sizeof *varies);
    Frame f = {.slot=nought(n,sizeof *f.slot)};
    for (size_t j = lo; j < hi; j++) {
        const size_t *v = aligned(h,a->at[j],n,last);
        if (!v) continue;
        size_t i = 0;
        while (i < n && v[i] == q[i]) i++;
        if (i == n) goto done; /* already observed */
        size_t k = i+1;
        while (k < n && v[k] == q[k]) k++;
        if (k == n && !varies[i]) varies[i] = true, f.slot[f.slots++] = i;
    }
    if (f.slots <= 1) goto done;
    size_t work = a->start[h->n_sym];
    runs_init(&f.columns,NONE), runs_init(&f.cells,NONE);
    for (size_t j = lo; j < hi; j++) {
        const size_t *v = aligned(h,a->at[j],n,last);
        if (!v) continue;
        size_t i = 0;
        while (i < n && (varies[i] || v[i] == q[i])) i++;
        if (i != n) continue;
        size_t p = a->at[j]/a->stride;
        const size_t *reply = v+n+1, *end = sequence(h,p)+a->length[p];
        if (!register_cell(&f,work,v,p,*reply,reply+1 < end ? reply[1] : NONE)) goto done;
    }
    answer = missing(&f,q);
done:
    free(varies), free(f.slot), free(f.names), free(f.cell);
    runs_free(&f.columns), runs_free(&f.cells);
    return answer;
}

/* A passage with j previous departures contributes another
 * (j+1)²-j² to the diagonal. At all times this fits in two spans
 * because the number of observed positions fits in one. */
void hold_exposure(Durations *d, size_t age, size_t site, bool exited) {
    d->at = nought_for(d->at,&d->cap,age+1,sizeof *d->at);
    Duration *z = d->at+age;
    z->record.trials++;
    if (!exited) return;
    if (z->site != site) z->site = site, z->here = 0;
    z->record.exits++;
    z->record.diagonal += (unsigned __int128)z->here+z->here+1;
    z->here++;
}

/* A run contributes one exposure at each return with a known successor.
 * An interval starting with the unit has an unknown onset. Its last
 * unit has no observed exit. Count several exits observed at one
 * place as a single source when considering its withdrawal. */
static void duration(Crossings *a, size_t u, size_t x, size_t n) {
    size_t place = x/a->stride, start = x%a->stride;
    if (!start || n <= 1) return;
    for (size_t j = 1; j < n && start+j+1 < a->length[place]; j++)
        hold_exposure(a->wait+u,j,place,j+1 == n);
}

const Departures *hold_duration(const Hold *h, size_t unit, size_t returns) {
    if (!h->past.wait || unit >= h->n_sym) return NULL;
    const Durations *d = h->past.wait+unit;
    return returns < d->cap ? &d->at[returns].record : NULL;
}

/* Keep offsets, since a prompt can move the sequence when it grows.
 * A gap of a full span keeps a window from crossing to another place. */
void hold_index(Hold *h, size_t before) {
    hold_unindex(h);
    if (!h->span || !h->n_sym) return;
    Crossings *a = &h->past;
    a->places = h->n_place > h->here ? h->n_place : h->here+1;
    a->length = nought(a->places,sizeof *a->length);
    a->start = nought(h->n_sym+1,sizeof *a->start);
    if (before > h->n_seq) refuse("a history past its end");
    size_t longest = 0;
    for (size_t p = 0; p < a->places; p++) {
        const size_t *seq = sequence(h,p);
        size_t n = a->length[p] = p == h->here ? before : h->place[p].n;
        if (n > longest) longest = n;
        for (size_t i = 0; i < n; i++) {
            if (seq[i] >= h->n_sym) refuse("a unit outside its history");
            a->start[seq[i]+1]++;
        }
    }
    a->stride = hold_sum(longest,h->span,"a history's stride");
    (void)hold_product(a->places,a->stride,"a history's locations");
    for (size_t u = 0; u < h->n_sym; u++) a->start[u+1] = hold_sum(a->start[u+1],a->start[u],"the retained units");
    a->at = nought(a->start[h->n_sym]+1,sizeof *a->at);
    size_t *next = nought(h->n_sym,sizeof *next);
    memcpy(next,a->start,h->n_sym*sizeof *next);
    for (size_t p = 0; p < a->places; p++) {
        const size_t *seq = sequence(h,p);
        for (size_t i = 0; i < a->length[p]; i++) a->at[next[seq[i]]++] = p*a->stride+i;
    }
    free(next);
    a->wait = nought(h->n_sym,sizeof *a->wait);
    for (size_t u = 0; u < h->n_sym; u++)
        for (size_t i = a->start[u], end = a->start[u+1]; i < end;) {
            size_t j = i+1;
            while (j < end && a->at[j]-a->at[j-1] == 1) j++;
            duration(a,u,a->at[i],j-i);
            i = j;
        }
}

typedef struct { size_t unit, at, end, weight; span mask; } Cue;

/* The same cue, however often repeated, buys its distinction just once.
 * Its price in bits is the width of the number of stretches per sighting.
 * A cue common enough to fill every stretch buys nothing. */
static size_t cues_of(const Hold *h, const size_t *q, size_t n, size_t last, Cue *c, size_t *total) {
    const size_t *a = h->past.start;
    size_t m = 0, stretches = a[h->n_sym]/h->span;
    for (size_t i = n; i--;) {
        size_t u = q[i];
        if (u == last || u >= h->n_sym) continue;
        size_t f = a[u+1]-a[u];
        if (!f || f >= stretches) continue;
        size_t j = 0;
        while (j < m && c[j].unit != u) j++;
        if (j < m) continue;
        size_t w = hold_places(stretches/f);
        c[m++] = (Cue){u,a[u],a[u+1],w,0};
        *total = hold_sum(*total,w,"the distinctions at a cut");
    }
    return m;
}

/* Count places where a cue was present on the left, on the right
 * and on both sides. Exchanging two continuations can reduce the
 * joint count by one and cannot change either marginal.
 *
 * Project just the surviving excess onto 'whole'. Divide each
 * product before subtracting. Compare the two remainders in a
 * common unit, borrowing one place if necessary. */
size_t hold_preserved(size_t n, size_t left, size_t right, size_t joint, size_t whole) {
    typedef unsigned __int128 Wide;
    if (joint > left || joint > right || left > n || right-joint > n-left)
        refuse("a return outside its exposure");
    if (joint <= 1 || (Wide)n*(joint-1) <= (Wide)left*right) return 0;
    Wide a = (Wide)whole*(joint-1), b = (Wide)whole*right;
    return (size_t)(a/left - b/n - ((a%left)*n < (b%n)*left));
}

/* Two incidence bits per cue and place. For one trade, the change
 * is zero unless both bits differ between its two places. Changing
 * both together has the opposite direction to changing them apart. */
typedef struct { span before, after; } Occupation;
enum { ABSENT_BOTH, ONLY_BEFORE, ONLY_AFTER, PRESENT_BOTH, STATES };

static void states(Occupation u, span lanes, span *c) {
    c[ABSENT_BOTH] = lanes & ~(u.before | u.after);
    c[ONLY_BEFORE] = u.before & ~u.after;
    c[ONLY_AFTER] = u.after & ~u.before;
    c[PRESENT_BOTH] = u.before & u.after;
}

/* The inner product of two responses across all unordered pairs
 * of places. Count the common states and match each state with its
 * complement. Take just the half in which the first cue was absent
 * later. Every pair with a nonzero product is counted exactly once. */
static void squared_response(Count *square, const Occupation *rows, size_t n,
                             size_t stride, size_t first, size_t second) {
    size_t cell[STATES][STATES] = {0};
    for (; n; rows += stride) {
        size_t width = n < SPAN_PLACES ? n : SPAN_PLACES;
        span lanes = ~(span)0 >> (SPAN_PLACES-width), a[STATES], b[STATES];
        states(rows[first],lanes,a), states(rows[second],lanes,b);
        for (size_t i = 0; i < STATES; i++)
            for (size_t j = 0; j < STATES; j++)
                cell[i][j] += stdc_count_ones(a[i]&b[j]);
        n -= width;
    }
    typedef unsigned __int128 Wide;
    Wide same = 0, opposite = 0;
    for (size_t i = 0; i <= ONLY_BEFORE; i++) for (size_t j = 0; j < STATES; j++) {
        Wide mass = (Wide)cell[i][j]*cell[PRESENT_BOTH-i][PRESENT_BOTH-j];
        if ((i == ABSENT_BOTH) == (j == ABSENT_BOTH || j == PRESENT_BOTH)) same += mass;
        else opposite += mass;
    }
    /* Same and opposite together cannot exceed the number of
     * unordered pairs of places. Their square can be wider. */
    Wide delta = same >= opposite ? same-opposite : opposite-same;
    span digits[] = {(span)delta,(span)(delta >> SPAN_PLACES)};
    Count x = {digits,digits[1] ? 1+1 : (digits[0]!=0),1+1};
    count_multiply(square,&x,&x);
}

/* A row sees only its projection of the corresponding coordinate
 * axis. The share Gii² / sum_j Gij² is at most the squared length
 * of that projection. All shares together fit in the dimension
 * of the space spanned by the actual responses. This is a ceiling
 * on a whole occurrence. A smaller proposal keeps its own mass. */
static void separate(Preserved *out, const size_t *which, size_t m,
                     const Occupation *rows, size_t n, size_t stride, size_t whole) {
    Count *energy = nought(m,sizeof *energy);
    Count factor = {0}, square = {0}, budget = {0}, issued = {0}, rest = {0};
    count_of(&factor,whole);
    for (size_t i = 0; i < m; i++) {
        for (size_t j = i+1; j < m; j++) {
            squared_response(&square,rows,n,stride,which[i],which[j]);
            count_add(energy+i,energy+i,&square);
            count_add(energy+j,energy+j,&square);
        }
        squared_response(&square,rows,n,stride,which[i],which[i]);
        count_add(energy+i,energy+i,&square);
        count_multiply(&budget,&factor,&square);
        count_divide(&issued,&rest,&budget,energy+i);
        if (issued.n > 1) refuse("an oversized preserved response");
        size_t ceiling = issued.n ? issued.limb[0] : 0;
        if (out[i].mass > ceiling) out[i].mass = ceiling;
        count_free(energy+i);
    }
    count_free(&factor), count_free(&square), count_free(&budget);
    count_free(&issued), count_free(&rest), free(energy);
}

typedef struct { size_t left, right, joint; } Incidence;

/* At a separator read its first return, including the intervening
 * units. Use the least frequent of them to find the same section
 * of each earlier history. Take at most one occurrence per place.
 * Count each remaining cue on either side of the section, through
 * one span or as far as this place was heard. */
size_t hold_returns(const Hold *h, const size_t *query, size_t n,
                    size_t last, size_t whole, Preserved *out) {
    const Crossings *a = &h->past;
    if (!a->start || !h->span || last >= h->n_sym || !whole) return 0;
    size_t least = a->start[last+1]-a->start[last], lag = 0, key = last, d = 1;
    while (d <= h->span && d <= n && query[n-d] != last) {
        size_t u = query[n-d];
        if (u >= h->n_sym) return 0;
        size_t f = a->start[u+1]-a->start[u];
        if (f < least) key = u, least = f, lag = d;
        d++;
    }
    if (d > h->span || d >= n || d == 1 || least <= 1) return 0;
    size_t m = n-d < h->span ? n-d : h->span, total = 0;
    Cue *c = nought(m,sizeof *c);
    m = cues_of(h,query+n-d-m,m,last,c,&total);
    size_t kept = 0;
    for (size_t j = 0; j < m; j++) {
        size_t i = 1;
        while (i < d && c[j].unit != query[n-i]) i++;
        if (i == d) c[kept++] = c[j];
    }
    if (!kept) { free(c); return 0; }
    Incidence *seen = nought(kept,sizeof *seen);
    size_t previous = NONE, visits = 0, room = 0;
    Occupation *rows = NULL;
    for (size_t i = a->start[key]; i < a->start[key+1]; i++) {
        size_t b = a->at[i], p = b/a->stride;
        if (p == previous) continue;
        size_t at = b%a->stride+lag;
        if (at <= d || at+1 >= a->length[p]) continue;
        const size_t *v = sequence(h,p)+at;
        if (*v != last || memcmp(v-d,query+n-d,d*sizeof *v)) continue;
        size_t block = visits/SPAN_PLACES, bit = visits%SPAN_PLACES;
        if (!bit) rows = nought_for(rows,&room,hold_product(block+1,kept,"the incidences"),sizeof *rows);
        Occupation *row = rows+block*kept;
        previous = p, visits++;
        size_t right = b+lag, left = right-d;
        for (size_t j = 0; j < kept; j++) {
            Cue *u = c+j;
            while (u->at < u->end && a->at[u->at] < left) u->at++;
            bool before = u->at > a->start[u->unit] && left-a->at[u->at-1] <= h->span;
            while (u->at < u->end && a->at[u->at] <= right) u->at++;
            bool after = u->at < u->end && a->at[u->at]-right <= h->span;
            if (before) row[j].before |= (span)1 << bit;
            if (after) row[j].after |= (span)1 << bit;
            seen[j].left += before, seen[j].right += after, seen[j].joint += before && after;
        }
    }
    size_t paid = 0, *index = nought(kept,sizeof *index);
    for (size_t j = 0; j < kept; j++) {
        Incidence e = seen[j];
        size_t x = hold_preserved(visits,e.left,e.right,e.joint,whole);
        if (x) index[paid] = j, out[paid++] = (Preserved){c[j].unit,x};
    }
    if (paid > 1) {
        separate(out,index,paid,rows,visits,kept,whole);
        size_t funded = 0;
        for (size_t i = 0; i < paid; i++) if (out[i].mass) out[funded++] = out[i];
        paid = funded;
    }
    free(index), free(rows), free(c), free(seen);
    return paid;
}

static span matches(const Crossings *a, Cue *c, const size_t *b, size_t n, size_t radius) {
    size_t at = c->at;
    while (at < c->end && a->at[at] < b[0] && b[0]-a->at[at] > radius) at++;
    c->at = at;
    if ((at == c->end || a->at[at] >= b[n-1]) &&
        (at == a->start[c->unit] || b[0]-a->at[at-1] > radius)) return 0;
    span mask = 0;
    for (size_t i = 0; i < n; i++) {
        while (at < c->end && a->at[at] < b[i]) at++;
        if (at > a->start[c->unit] && b[i]-a->at[at-1] <= radius) mask |= (span)1 << i;
    }
    c->at = at;
    return mask;
}

/* Starting at the distant end, withdraw every cue whose removal still
 * pays for the crossing. A kept cue is necessary in the surviving set
 * since subsequent withdrawals can only decrease the sum. Prefer the
 * shortest sufficient stretch on ties. */
static size_t reach(const Crossings *a, const Cue *c, size_t n, size_t price, size_t score, size_t b, size_t lane) {
    size_t length = 0;
    while (n--) {
        if (!(c[n].mask >> lane & 1)) continue;
        if (score-c[n].weight >= price) {
            score -= c[n].weight;
            continue;
        }
        size_t lo = a->start[c[n].unit], hi = c[n].at;
        while (lo < hi) {
            size_t mid = lo+((hi-lo)>>1);
            if (a->at[mid] < b) lo = mid+1;
            else hi = mid;
        }
        if (b-a->at[lo-1] > length) length = b-a->at[lo-1];
    }
    return length;
}

void crossing_free(Crossing *c) {
    free(c->site), free(c->which), free(c->arrivals), free(c->votes);
    free(c->deficit), free(c->prompt), free(c->residue), free(c->weights), free(c->rate);
    *c = (Crossing){0};
}

static void attend(Crossing *c, size_t b) {
    c->site = room_for(c->site,&c->cap,c->n+1,sizeof *c->site);
    c->site[c->n++] = (Witness){.cut=b};
}

static size_t contacts_at(const Hold *h, const Crossing *r, size_t j, size_t *order, bool *met) {
    const Crossings *a = &h->past;
    size_t b = r->site[j].cut, at = b%a->stride, n = 0;
    const size_t *seq = sequence(h,b/a->stride);
    for (size_t k = 0; k < h->span && k < at; k++) {
        size_t u = r->which[seq[at-1-k]];
        if (!u || met[u-1]) continue;
        met[u-1] = true, order[n++] = u-1;
    }
    for (size_t k = 0; k < n; k++) met[order[k]] = false;
    return n;
}

static size_t triangle(size_t n) {
    return n ? hold_product(n,n-1,"the pairs of cues") >> 1 : 0;
}

/* Each ordered pair in the question has a single budget. Divide it
 * among the earlier passages that witnessed it in that order. The
 * common unit is the number of admitted places, so every witness of
 * a pair can receive a share even when they all saw that pair. */
static size_t divide_pairs(Quota *share, const size_t *order, size_t n, size_t budget) {
    size_t sum = 0;
    for (size_t j = 0; j < n; j++) {
        size_t start = triangle(order[j]);
        for (size_t i = 0; i < j; i++) {
            if (order[i] >= order[j]) continue;
            Quota *q = share+start+order[i];
            if (!budget) sum += q->total++ == 0;
            else {
                q->budget = budget;
                sum = hold_sum(sum,quota_take(q,1),"a place's share");
            }
        }
    }
    return sum;
}

/* Give each matched cue its weight and its weighted rank in the
 * question, newest first. Traverse the earlier side in that same
 * direction. Each ordered pair pays the product of the weights times
 * the rank difference. Opposite orders cancel before entry. */
static void oriented(const Hold *h, Crossing *r, const Cue *cue, size_t m) {
    bool *met = nought(m,sizeof *met);
    size_t *order = nought(m,sizeof *order), count = 0, pairs = 0;
    Quota *share = nought(triangle(m),sizeof *share);
    for (size_t i = 0; i < m; i++) r->which[cue[i].unit] = i+1;
    enum { MASS, RANK, CHANNELS };
    Trail t = passage_new(CHANNELS);
    for (size_t j = 0; j < r->n; j++) {
        size_t n = contacts_at(h,r,j,order,met);
        t.sum[MASS] = t.sum[RANK] = t.area[0] = (Ratio){0};
        for (size_t k = 0; k < n; k++) {
            size_t u = order[k]+1, w = cue[order[k]].weight;
            Ratio step[CHANNELS] = {{w,0},{hold_product(w,u,"a cue's rank"),0}};
            passage_add(&t,step);
        }
        if (t.area[0].up) {
            r->site[count++] = r->site[j];
            pairs += divide_pairs(share,order,n,0);
        }
    }
    size_t total = hold_product(count,pairs,"the funded contacts"), paid = 0;
    size_t room = SIZE_MAX >> (SPAN_PLACES >> 1);
    if (count > room) refuse("the witnesses of a crossing");
    Quota q = {room-count,total,0};
    for (size_t j = 0; j < count; j++) {
        size_t n = contacts_at(h,r,j,order,met);
        size_t w = divide_pairs(share,order,n,count);
        paid = hold_sum(paid,w,"the apportioned contacts");
        /* Only when the vote pairs would outgrow a span, keep one
         * place per witness and carry the balance across the sites. */
        r->site[j].weight = total > room ? 1+quota_take(&q,w) : w;
    }
    if (paid != total || q.phase) refuse("a missing contact share");
    for (size_t i = 0; i < m; i++) r->which[cue[i].unit] = 0;
    r->n = count;
    passage_free(&t), free(share), free(order), free(met);
}

void hold_cross(const Hold *h, Crossing *r, const size_t *query, size_t n, size_t last) {
    crossing_free(r);
    r->ready = true, r->length = NONE;
    const Crossings *a = &h->past;
    if (!a->start || last >= h->n_sym || !n) return;
    size_t from = a->start[last], end = a->start[last+1];
    if (end-from <= 1) return;
    size_t price = hold_places(end-from), total = 0;
    if (n > h->span) query += n-h->span, n = h->span;
    Cue *c = nought(n,sizeof *c);
    size_t m = cues_of(h,query,n,last,c,&total);
    if (m <= 1 || total < price) { free(c); return; }

    size_t width = hold_places(total);
    span *sum = nought(width,sizeof *sum), *piece = nought(width,sizeof *piece), *cost = nought(width,sizeof *cost);
    for (size_t k = 0; k < width; k++) cost[k] = price >> k & 1 ? ~(span)0 : 0;
    size_t best = NONE, most = 0, near = 0;
    while (from < end) {
        const size_t *b = a->at+from;
        size_t lanes = end-from < SPAN_PLACES ? end-from : SPAN_PLACES;
        memset(sum,0,width*sizeof *sum);
        for (size_t j = 0; j < m; j++) {
            span mask = c[j].mask = matches(a,c+j,b,lanes,h->span);
            if (!mask) continue;
            for (size_t k = 0; k < width; k++) piece[k] = c[j].weight >> k & 1 ? mask : 0;
            planes_add(sum,width,sum,width,piece,width,1);
        }
        span below, same, above;
        planes_order(&below,&same,&above,sum,width,cost,width,1);
        for (span live = same | above; live; live &= live-1) {
            size_t i = stdc_trailing_zeros(live), p = b[i]/a->stride;
            if (b[i]%a->stride+1 == a->length[p]) continue;
            if (best != NONE && best/a->stride != p) attend(r,best), best = NONE;
            size_t score = 0;
            for (size_t k = width; k--;) score = (score<<1) + (size_t)(sum[k] >> i & 1);
            if (best != NONE && score < most) continue;
            size_t len = reach(a,c,m,price,score,b[i],i);
            if (best == NONE || score > most || len < near) best = b[i], most = score, near = len;
        }
        from += lanes;
    }
    if (best != NONE) attend(r,best);
    free(sum), free(piece), free(cost);
    if (r->n > 1) {
        r->which = nought(h->n_sym,sizeof *r->which);
        oriented(h,r,c,m);
        r->arrivals = nought(r->n,sizeof *r->arrivals);
    }
    free(c);
}

size_t hold_window(const Hold *h, const Witness *w, const size_t **at) {
    const Crossings *a = &h->past;
    size_t p = w->cut/a->stride, i = w->cut%a->stride;
    size_t n = a->length[p]-i-1;
    *at = sequence(h,p)+i;
    return n < h->span ? n : h->span;
}

size_t hold_beyond(const Hold *h, const Witness *w) {
    const Crossings *a = &h->past;
    size_t p = w->cut/a->stride, i = w->cut%a->stride+1+w->after;
    return i < a->length[p] ? sequence(h,p)[i] : NONE;
}

/* Each place contributes at most one vote. Match a suffix of the
 * current passage against what followed the crossing in that place.
 * A match right back to the crossing also includes the crossing. No
 * candidate is allowed to see the unit it is about to predict. */
static void follow(const Hold *h, Witness *w, const size_t *past, size_t n, size_t last) {
    const Crossings *a = &h->past;
    size_t p = w->cut/a->stride, start = w->cut%a->stride+1;
    size_t len = a->length[p]-start, width = n+(last!=NONE);
    /* The support moves forward only when this place participates.
     * The next search has a full span ahead of the consumed part.
     * Preserve the earlier side for matching, never for reissue. */
    if (len-w->from > h->span) len = w->from+h->span;
    const size_t *seq = sequence(h,p)+start;
    w->depth = 0;
    for (size_t j = w->from; j < len; j++) {
        size_t k = 0;
        while (k < j && k < width) {
            size_t u = width-1-k;
            if (seq[j-1-k] != (u < n ? past[u] : last)) break;
            k++;
        }
        if (k == j && k == width) k++;
        if (k > w->depth) w->depth = k, w->unit = seq[j], w->after = j+1;
        if (k > width) break;
    }
}

static void advance(const Hold *h, Crossing *c, const size_t *past, size_t n, size_t separator) {
    for (size_t j = 0; j < c->active; j++) c->which[c->arrivals[j].unit] = 0;
    c->length = n+(separator!=NONE);
    c->active = c->total = c->depth = 0;
    for (size_t j = 0; j < c->n; j++) {
        Witness *w = c->site+j;
        follow(h,w,past,n,separator);
        if (!w->depth) continue;
        if (!c->which[w->unit]) {
            c->arrivals[c->active++] = (Following){.unit=w->unit};
            c->which[w->unit] = c->active;
        }
        Following *v = c->arrivals+(c->which[w->unit]-1);
        if (w->depth > v->strongest) v->second = v->strongest, v->strongest = w->depth;
        else if (w->depth > v->second) v->second = w->depth;
        if (v->second > c->depth) c->depth = v->second;
    }
    if (!c->depth) return;
    for (size_t j = 0; j < c->n; j++) {
        Witness *w = c->site+j;
        if (w->depth < c->depth) continue;
        Following *v = c->arrivals+c->which[w->unit]-1;
        v->seen++, c->total++;
        v->vote.mass += w->weight, v->vote.diagonal += w->weight*w->weight;
        w->from = w->after;
    }
}

void hold_follow(const Hold *h, Crossing *c, const size_t *past, size_t n, size_t separator) {
    if (c->n <= 1) return;
    size_t length = n+(separator!=NONE);
    if (length == c->length) return;
    if (c->length != NONE && length < c->length) refuse("a passage rewound without a reset");
    /* The history of choices is already in the saved holarchy. Only
     * after a reload must we walk it to recover the consumed offers. */
    for (size_t k = c->length == NONE ? 0 : c->length+1; k < length; k++) advance(h,c,past,k,NONE);
    advance(h,c,past,n,separator);
}
