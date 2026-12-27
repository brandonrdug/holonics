#include "holarchy/recurrence.h"
#include <stdlib.h>
#include <string.h>

/* A mark is literal. A lexical unit is represented by its distance
 * to the next equal unit in the observed prefix, or zero when new
 * in a backward reading. These distances specify the entire equality
 * pattern and are unchanged by any injective renaming. At a site we
 * also record the distance to the previous equal unit. This is the
 * outcome to be predicted, never a feature of that same prediction. */
typedef struct { size_t sign, link; } Site;
typedef struct Recurrence {
    size_t units, cuts, epoch, space;
    size_t kinds, radix, wall;
    Site *seq;
    size_t *head;
} Recurrence;

void recurrence_clear(Registers *r) {
    Recurrence *s = r->recurrence;
    if (s) free(s->head), free(s->seq), free(s);
    r->recurrence = NULL;
}

/* A unit across a change of cut or through a different band ends
 * this sample. There is no transition across two simultaneous places. */
static size_t meaning(const Registers *r, const Level *l, size_t u) {
    size_t root = l->unit_node[u];
    if (!root) return NONE;
    for (size_t a = root; a; a = l->runs.node[a].parent) {
        size_t x = l->runs.node[a].sym;
        if (x >= r->kinds || x-r->others < r->n_others) return NONE;
        if (r->sep[x]) return a == root && !l->runs.node[a].parent ? x : NONE;
    }
    return r->kinds;
}

void recurrence_prepare(Registers *r) {
    if (!r || !r->witnessed || !r->any || !r->h->voiced) return;
    const Hold *t = &r->h->hold;
    const Level *l = r->h->lv;
    if (!t->n_place || !l->n_units) return;
    Recurrence *s = r->recurrence;
    if (s && s->units == t->heard && s->epoch == r->h->spelling_epoch && s->cuts == r->reads && s->space == r->space) return;
    recurrence_clear(r);
    size_t size = hold_sum(t->n_seq,t->n_place+1,"the sample");
    for (size_t p = 0; p < t->n_place; p++) size = hold_sum(size,t->place[p].n,"the sample");
    size_t b = hold_places(size)+1, k = r->kinds;
    s = r->recurrence = nought(1,sizeof *s);
    s->units = t->heard, s->cuts = r->reads, s->epoch = r->h->spelling_epoch, s->space = r->space;
    s->radix = b, s->kinds = k, s->wall = hold_sum(k,b,"the cut alphabet");
    s->head = nought(hold_product(k,b,"the nearest cut"),sizeof *s->head);
    s->seq = nought(size+1,sizeof *s->seq);
    size_t *kind = nought(l->n_units,sizeof *kind), *seen = nought(l->n_units,sizeof *seen);
    for (size_t u = 0; u < l->n_units; u++) kind[u] = meaning(r,l,u);
    size_t at = 0, wall = hold_product(b,s->wall,"a boundary");
    for (size_t p = 0; p <= t->n_place; p++) {
        const size_t *seq = p == t->n_place ? t->seq : t->place[p].seq;
        size_t n = p == t->n_place ? t->n_seq : t->place[p].n;
        size_t cut = NONE, when = 0;
        s->seq[at++].sign = wall;
        size_t start = at;
        for (size_t j = 0; j < n; j++) {
            size_t u = seq[j], x = u < l->n_units ? kind[u] : NONE;
            if (x != NONE && x == r->space) continue;
            if (x == NONE) {
                s->seq[at++].sign = wall, start = at, cut = NONE;
                continue;
            }
            /* Link sites by a cue that precedes them. Each visit
             * contributes one trial, including first uses. */
            if (cut != NONE && at-when < b) {
                size_t slot = cut*b + (at-when);
                s->seq[at].link = s->head[slot], s->head[slot] = at;
            }
            s->seq[at].sign = b*x;
            if (x < k) cut = x, when = at;
            else {
                size_t old = seen[u];
                if (old >= start && at-old < b) {
                    s->seq[old].sign += (at-old)*b;
                    s->seq[at].sign += at-old;
                }
                seen[u] = at;
            }
            at++;
        }
    }
    free(kind), free(seen);
}

/* The endpoint is omitted. A backward step of depth d must hide
 * the distance d itself as well as any greater distance, since it
 * would point into the answer. A match of length l also supplies
 * every shorter suffix containing the cue and the candidate. */
static void votes(const Recurrence *s, const size_t *q, size_t n, size_t lag, size_t *count) {
    size_t b = s->radix, k = s->kinds;
    for (size_t at = s->head[q[lag]*b+lag]; at; at = s->seq[at].link) {
        size_t l = 0;
        while (l < n) {
            size_t x = s->seq[at-l-1].sign/b;
            if (x == s->wall) break;
            if (x > k+l) x = k;
            if (q[l+1] != x) break;
            l++;
        }
        if (l < lag) continue;
        size_t d = s->seq[at].sign%b;
        count[l*b]++;
        if (d && d <= l) count[l*b+d]++;
    }
    for (size_t l = n; l > lag; l--)
        for (size_t i = 0; i < l; i++) count[(l-1)*b+i] += count[l*b+i];
}

Repetition recurrence_read(const Registers *r, const Reach *g) {
    const Recurrence *s = r->recurrence;
    if (!s || g->from != NONE || g->composed || !g->hist.n) return (Repetition){0};
    const size_t *v = g->hist.at;
    size_t n = 0, at = g->hist.n, k = s->kinds, b = s->radix, lag = 0;
    size_t key[SPAN_PLACES+1];
    Repetition words[SPAN_PLACES+1];
    while (at && n+1 < b) {
        size_t x = v[--at];
        if (x == r->space) continue;
        if (x >= k || x-r->others < r->n_others) break;
        size_t end = at+1;
        n++;
        if (r->sep[x]) {
            if (!lag) lag = n;
            key[n] = x;
        } else {
            while (at && v[at-1] < k && v[at-1]-r->others >= r->n_others && !r->sep[v[at-1]]) at--;
            key[n] = k;
            for (size_t j = n-1; j; j--)
                if (words[j].length == end-at && !memcmp(v+words[j].at,v+at,(end-at)*sizeof *v)) {
                    key[n] += n-j;
                    break;
                }
        }
        words[n] = (Repetition){at,end-at,0};
    }
    if (!lag) return (Repetition){0};
    size_t *count = nought(b*b,sizeof *count);
    votes(s,key,n,lag,count);
    Repetition result = {0};
    for (size_t l = n; l >= lag; l--) {
        size_t *row = count+l*b, best = 0, high = 0, next = 0;
        for (size_t d = 1; d <= l; d++) {
            if (row[d] > high) next = high, high = row[d], best = d;
            else if (row[d] > next) next = row[d];
        }
        /* A well observed absence blocks a shorter analogy. Admit
         * a unique winner observed more than once above uniform
         * occurrence over the suffix. Price the return unconditionally
         * under the (l+1)-ary symmetric Dirichlet prior over the l
         * return distances plus non-return: (high + 1) / (row[0] + l + 1). */
        if (!high && row[0] > 1+hold_places(row[0])) break;
        if (high > 1 && high > next && (unsigned __int128)high*l > row[0]) {
            /* A shorter suffix cannot erase evidence against its
             * particular candidate. In a longer context of length j
             * a uniform return to each position would give m/j
             * hits. Keep a deficit larger than the bit length of m
             * as an objection to that position alone. */
            bool opposed = false;
            for (size_t j = l+1; j <= n; j++) {
                const size_t *longer = count+j*b;
                size_t m = longer[0];
                if (m > (unsigned __int128)j*(longer[best]+hold_places(m))) opposed = true;
            }
            if (!opposed) {
                size_t unit = (size_t)1 << HOLD_FRACTION;
                size_t den = hold_sum(row[0], l + 1, "recurrence Dirichlet");
                size_t rate = (size_t)(((unsigned __int128)(high + 1) * unit) / den);
                if (!rate) rate = 1;
                if (rate >= unit) rate = unit - 1;
                result = words[best], result.rate = rate;
            }
            break;
        }
    }
    free(count);
    return result;
}
