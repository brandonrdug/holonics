/* A current reading of the hold. Only completed past units enter
 * the divisions. The question can read those divisions but cannot
 * allocate itself a new observation in the population. */
#include "holarchy/holarchy.h"
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 Wide;

enum { EMPTY, SHARED, DISTINCT, FIRST };

/* Keep one row per nonempty support. From a terminal climb only
 * to the first previously reached prefix. That prefix now has a
 * new descendant branch, or it is itself a new terminal. Every
 * other nonterminal along a single branch can use the row below. */
static void prefix_rows(Locale *r, const Level *l, size_t symbols) {
    size_t count = 0, other = NONE;
    r->nodes = l->runs.n_nodes;
    r->row = nought(r->nodes,sizeof *r->row);
    for (size_t u = 0; u < symbols; u++) {
        if (!r->units[u*(r->classes+1)+r->classes]) continue;
        if (u>=l->n_units || !l->unit_node[u]) refuse("a current unit without its spelling");
        size_t x = l->unit_node[u];
        other = x, count++;
        while (x != NONE && r->row[x] == EMPTY) {
            r->row[x] = SHARED;
            x = l->runs.node[x].parent;
        }
        if (x != NONE) r->row[x] = DISTINCT;
        r->row[other] = DISTINCT;
    }
    /* The topmost distinct row holds the entire population. Even
     * the empty prefix may have an only child. */
    if (!count) refuse("an empty volume");
    size_t root = other;
    for (size_t x = other; x != NONE; x = l->runs.node[x].parent)
        if (r->row[x] == DISTINCT) root = x;
    r->row[root] = FIRST, r->rows = 1;
    for (size_t x = 0; x < r->nodes; x++)
        if (r->row[x] == DISTINCT) r->row[x] = FIRST + r->rows++;
    if (r->rows > count+(count-1)) refuse("more prefix classes than a tree can hold");
}

void locale_index(Holarchy *h) {
    Hold *t = &h->hold;
    hold_locale(t);
    Locale *r = t->past.locale;
    if (!r || !r->classes || r->through) return;
    const Level *l = h->lv;
    size_t k = r->classes;
    hold_interfaces(t);
    prefix_rows(r,l,t->n_sym);
    r->through = nought(hold_product(k+1,r->rows,"the current prefixes"),sizeof *r->through);
    r->flank = nought(r->rows,sizeof *r->flank);
    for (size_t u = 0; u < t->n_sym; u++) {
        size_t *w = r->units+u*(k+1);
        if (!w[k]) continue;
        const Junction *j = t->past.sides.joint+u;
        span yes = j->in.total > 1 ? j->left : ~(span)0;
        span no = j->in.total > 1 ? ~j->left : ~(span)0;
        size_t last = NONE;
        for (size_t x = l->unit_node[u]; x != NONE; x = l->runs.node[x].parent) {
            if (r->row[x] == SHARED) r->row[x] = last;
            if (r->row[x] == last) continue;
            last = r->row[x];
            size_t row = last-FIRST;
            r->flank[row].present |= yes, r->flank[row].absent |= no;
            size_t *p = r->through+row*(k+1);
            for (size_t i = 0; i <= k; i++) p[i] += w[i];
        }
    }
    if (r->row[0] != FIRST) refuse("a missing root population");
}

static const size_t *below(const Locale *r, size_t x) {
    return x < r->nodes && r->row[x] >= FIRST ? r->through+(r->row[x]-FIRST)*(r->classes+1) : NULL;
}

/* A continuation need never have been an initial. Merge the
 * two ordered child lists, advancing both on a common letter.
 * An empty branch created while asking cannot admit a new exit. */
typedef struct { size_t begins, continues, first, next; } Paths;

static size_t advance(const Runs *tree, size_t at, bool restart, Paths *p) {
    const Spelling *root = tree->node, *here = root+at;
    size_t a = restart && p->begins < root->kid_len ? tree->kid[root->kid_off+p->begins] : NONE;
    size_t b = at && p->continues < here->kid_len ? tree->kid[here->kid_off+p->continues] : NONE;
    size_t x = a == NONE ? NONE : tree->node[a].sym;
    size_t y = b == NONE ? NONE : tree->node[b].sym;
    p->first = x <= y ? a : NONE;
    p->next = y <= x ? b : NONE;
    p->begins += p->first != NONE;
    p->continues += p->next != NONE;
    return x < y ? x : y;
}

static size_t frequency(const Locale *r, const size_t *v) {
    return v ? v[r->classes] : 0;
}

/* Compare the two shares of this same prefix. One copy of
 * the ground for each distinct unit observed in the class. */
static size_t lift(const Locale *r, const Crossing *c, const size_t *v) {
    size_t k = r->classes, n = r->through[k], unit = (size_t)1 << HOLD_FRACTION;
    if (!v || !v[k]) return unit;
    Wide num = 0, den = 0;
    for (size_t j = 0; j < k; j++) {
        size_t w = c->weights[j];
        if (!w) continue;
        size_t a = v[j]*n + r->distinct[j]*v[k];
        size_t b = (r->through[j]+r->distinct[j])*v[k];
        num += (Wide)w*unit*a/b;
        den += w;
    }
    return num > den ? (size_t)(num/den) : 1;
}

/* A pair from different places contributes only if it names
 * the same whole unit. Rate its proposal at that unit's own
 * share, before projecting the competing paths to letters. */
static void proposals(Holarchy *h, size_t edge) {
    const Hold *t = &h->hold;
    const Locale *r = t->past.locale;
    Crossing *c = &h->crossing;
    Phrase *p = &c->phrase;
    if (p->ready && p->last == h->n_wrote && p->open == edge) return;
    p->ready = true, p->last = h->n_wrote, p->open = edge;
    hold_phrase(t,p,h->wrote,h->n_wrote,edge);
    if (!p->matched) return;
    size_t k = r->classes, one = (size_t)1<<HOLD_FRACTION, total = p->matched*p->matched;
    for (size_t i = 0; i < p->n; i++) {
        Continuation *z = p->word+i;
        const size_t *q = r->units+z->unit*(k+1);
        if (!q[k] || !z->pairs) continue;
        size_t x = lift(r,c,q);
        size_t paid = (size_t)((Wide)(one+one)*x/(x+one));
        z->grant = (size_t)((Wide)r->through[k]*paid*z->pairs/total);
    }
}

static size_t arrivals(Phrase *p, const Level *l, size_t at, size_t n, size_t *own) {
    size_t sum = 0;
    p->add = room_for(p->add,&p->room,n,sizeof *p->add);
    memset(p->add,0,n*sizeof *p->add);
    for (size_t i = 0; i < p->n; i++) {
        const Continuation *z = p->word+i;
        if (!z->grant || z->unit >= l->n_units) continue;
        size_t x = l->unit_node[z->unit];
        if (!x) continue;
        if (x == at) {
            *own = z->grant;
            sum += z->grant;
            continue;
        }
        while (x && l->runs.node[x].parent != at) x = l->runs.node[x].parent;
        if (!x || l->runs.node[x].sym >= n) continue;
        p->add[l->runs.node[x].sym] += z->grant;
        sum += z->grant;
    }
    return sum;
}

/* Pay a flank exactly where its previously open question is
 * decided. Every spelling under that child must give the same
 * verdict. An untested unit keeps both outcomes possible. */
static size_t role(const Locale *r, const Junction *j, size_t x) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    if (!j || !j->bit || x>=r->nodes || r->row[x]<FIRST) return one;
    Support z = r->flank[r->row[x]-FIRST];
    if (!(j->bit & z.present)) return j->refused;
    if (!(j->bit & z.absent)) return j->accepted;
    return one;
}

const size_t *locale_offer(Holarchy *h, size_t edge) {
    Hold *t = &h->hold;
    if (!t->past.locale) locale_index(h);
    Locale *r = t->past.locale;
    if (!r || !r->classes) return NULL;
    const Level *l = h->lv;
    size_t k = r->classes, one = (size_t)1 << HOLD_FRACTION;
    Crossing *c = &h->crossing;
    if (!c->deficit) {
        c->deficit = nought(k+1,sizeof *c->deficit);
        c->weights = nought(k,sizeof *c->weights);
        c->residue = nought(k+1,sizeof *c->residue);
        for (size_t j = h->prompt_at; j < t->n_seq; j++) locale_observe(t,c,t->seq[j]);
        locale_read(t,c);
    }
    if (!c->earned) return NULL;
    Quota take = {l->m.wave,c->stake,0};
    h->lv->m.accept = quota_take(&take,c->earned);
    if (!h->lv->m.accept) return NULL;
    size_t n = l->m.port_of_len, at = l->places[h->here].at;
    const Runs *tree = &l->runs;
    const size_t *prefix = below(r,at);
    if (!frequency(r,prefix)) return NULL;
    /* Today's separator may once have begun a longer unit. Move
     * to its successor only when every retained occurrence in the
     * prefix population has actually ended at this boundary. */
    if (edge < t->n_sym && prefix[k] == r->units[edge*(k+1)+k]) {
        at = 0;
        prefix = r->through;
    } else edge = NONE;
    proposals(h,edge);
    size_t u = tree->node[at].n;
    const size_t *end = !at ? r->through : u<t->n_sym ? r->units+u*(k+1) : NULL;
    size_t N = frequency(r,r->through), e = frequency(r,end);
    size_t left = edge != NONE ? edge : h->n_wrote ? h->wrote[h->n_wrote-1] : NONE;
    const Junction *j = left<t->n_sym && (!at || !e) ? t->past.sides.joint+left : NULL;
    if (role(r,j,at) != one) j = NULL;
    size_t a = lift(r,c,end), b = lift(r,c,prefix);
    size_t own = 0, extra = arrivals(&c->phrase,l,at,n,&own);
    size_t here = frequency(r,prefix);
    Wide revised = (Wide)here*b+extra;
    bool changed = false;
    c->rate = room_for(c->rate,&c->room,n,sizeof *c->rate);
    for (size_t x = 0; x < n; x++) c->rate[x] = one;
    /* A finished word can be the prefix of a longer one. Count
     * continuation and a fresh beginning under the same conditioning
     * before taking their ratio. Each candidate is visited once. */
    Paths path = {0};
    for (size_t x; (x = advance(tree,at,e!=0,&path)) != NONE;) {
        if (x >= n) continue;
        const size_t *first = below(r,path.first), *next = below(r,path.next);
        size_t f = frequency(r,first), g = frequency(r,next);
        if (!f && !g) continue;
        Wide total = (Wide)g*N + (Wide)e*f;
        if (!total) continue;
        Wide on = ((Wide)g*lift(r,c,next)+c->phrase.add[x])*N*one;
        Wide start = ((Wide)e*a+own)*f*lift(r,c,first);
        Wide ratio = (on+start)*here/(total*revised);
        if (j && j->bit) {
            size_t branch = at ? path.next : path.first;
            ratio = ratio*role(r,j,branch)/one;
        }
        c->rate[x] = ratio > one*one ? one*one : ratio ? (size_t)ratio : 1;
        changed |= c->rate[x] != one;
    }
    return changed ? c->rate : NULL;
}
