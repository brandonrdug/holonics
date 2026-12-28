/* A current reading of the hold. Only completed past units enter
 * the divisions. The question can read those divisions but cannot
 * allocate itself a new observation in the population. */
#include "holarchy/holarchy.h"
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 Wide;
typedef unsigned _BitInt(SPAN_PLACES << 1 << 1) Dividend;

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
        if (!r->units.total[u]) continue;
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

/* Join the supports before placing the live counts. The second
 * visit to the same spelling traverses exactly the same rows. */
static void distribute(const Holarchy *h, Locale *r) {
    const Level *l = h->lv;
    for (size_t u = 0; u < h->hold.n_sym; u++) {
        if (!r->units.total[u]) continue;
        size_t last = NONE;
        for (size_t x = l->unit_node[u]; x != NONE; x = l->runs.node[x].parent) {
            if (r->row[x] == SHARED) r->row[x] = last;
            if (r->row[x] == last) continue;
            last = r->row[x];
            class_merge(&r->through,last-FIRST,&r->units,u);
        }
    }
}

static bool word_byte(const Holarchy *h, size_t x) {
    return x < ((size_t)1 << CHAR_BIT) && x < h->n_cut0 && h->cut0[x] == CUT_WORD;
}

/* Populate intra-word CUT_WORD -> CUT_WORD byte-pair counts and word-end counts
 * from r->units so Locale can veto unseen cross-domain suffix splices where the
 * whole-word prefix trie has no entry. */
static void pair_pass(const Holarchy *h, Locale *r, size_t octets) {
    const Level *l = h->lv;
    const Runs *tree = &l->runs;
    for (size_t u = 0; u < h->hold.n_sym && u < r->units.n; u++) {
        if (!r->units.total[u] || u >= l->n_units || !l->unit_node[u]) continue;
        size_t node = l->unit_node[u];
        if (!tree->node[node].parent) continue;
        size_t last = tree->node[node].sym, nxt = NONE;
        if (word_byte(h, last)) class_merge(&r->end, last, &r->units, u);
        for (size_t z = node; z; z = tree->node[z].parent) {
            size_t sym = tree->node[z].sym;
            if (nxt != NONE && word_byte(h, sym) && word_byte(h, nxt))
                class_merge(&r->edge, sym * octets + nxt, &r->units, u);
            nxt = sym;
        }
    }
}

static void pair_index(const Holarchy *h, Locale *r) {
    if (!h->n_cut0 || r->edge.count) return;
    size_t octets = (size_t)1 << CHAR_BIT;
    class_rows(&r->edge, octets * octets, r->classes);
    class_rows(&r->end, octets, r->classes);
    r->edge_tot = nought(octets, sizeof *r->edge_tot);
    pair_pass(h, r, octets);
    class_pack(&r->edge), class_pack(&r->end);
    pair_pass(h, r, octets);
    for (size_t a = 0; a < octets; a++) {
        size_t sum = r->end.total[a];
        for (size_t b = 0; b < octets; b++) sum += r->edge.total[a * octets + b];
        r->edge_tot[a] = sum;
    }
}

/* One-sided intra-word pair veto: when the word-prefix trie left c->rate[x] neutral,
 * dampen out-of-domain CUT_WORD continuations (ratio < one) without boosting or
 * touching separators/whitespace (Phase14ScalingProofs.lean: ebUpper_preserves_veto). */
static bool apply_pair_veto(const Holarchy *h, const Locale *r, Crossing *c, size_t edge, size_t n) {
    const Level *l = h->lv;
    size_t at = l->places[h->here].at, octets = (size_t)1 << CHAR_BIT;
    if (!r->edge.count || !h->n_cut0 || !at || edge != NONE) return false;
    size_t prev = l->runs.node[at].sym;
    if (!word_byte(h, prev) || !r->edge_tot[prev]) return false;
    size_t one = (size_t)1 << HOLD_FRACTION, base = prev * octets, tot_p = r->edge_tot[prev];
    Wide cls_p = class_read(&r->end, prev, c->weights);
    for (size_t x = 0; x < octets; x++)
        if (word_byte(h, x) && r->edge.total[base + x]) cls_p += class_read(&r->edge, base + x, c->weights);
    if (!cls_p) return false;
    size_t total = r->total[r->classes];
    Wide gnd_p = (Wide)c->ground * tot_p;
    bool changed = false;
    for (size_t x = 0; x < octets && x < n; x++) {
        if (c->rate[x] != one || !word_byte(h, x)) continue;
        size_t tx = r->edge.total[base + x];
        if (!tx) continue;
        size_t cx = class_read(&r->edge, base + x, c->weights);
        Dividend num = ((Dividend)cx * total + (Wide)c->ground * tx) * tot_p;
        Dividend den = ((Dividend)cls_p * total + gnd_p) * tx;
        if (!den) continue;
        Dividend ratio = num * one / den;
        if (ratio >= one) continue;
        c->rate[x] = ratio ? (size_t)ratio : 1;
        changed = true;
    }
    return changed;
}

void locale_index(Holarchy *h) {
    Hold *t = &h->hold;
    hold_locale(t);
    Locale *r = t->past.locale;
    if (!r || !r->classes || r->through.count) return;
    prefix_rows(r,h->lv,t->n_sym);
    class_rows(&r->through,r->rows,r->classes);
    distribute(h,r);
    class_pack(&r->through);
    distribute(h,r);
    if (r->row[0]!=FIRST) refuse("a missing root population");
    size_t k = r->classes;
    r->total = nought(k+1,sizeof *r->total);
    r->total[k] = r->through.total[0];
    for (size_t i = 0; i < k; i++) r->total[i] = class_count(&r->through,0,i);
    pair_index(h,r);
}

static size_t prefix_at(const Locale *r, size_t x) {
    return x<r->nodes && r->row[x]>=FIRST ? r->row[x]-FIRST : NONE;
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

typedef struct { size_t count; Wide paid; } Volume;

/* In the posterior average the class size and its copies of
 * the ground cancel the conditional denominator. Thus prefixes
 * are exact sums of whole words before any relative division. */
static Volume volume(const Locale *r, const Crossing *c, const ClassRows *table, size_t row) {
    if (row>=table->n || !table->total[row]) return (Volume){0};
    size_t n = table->total[row], total = r->total[r->classes];
    size_t hits = class_read(table,row,c->weights);
    return (Volume){n,(Wide)hits*total+(Wide)c->ground*n};
}

static Volume under(const Locale *r, const Crossing *c, size_t x) {
    return volume(r,c,&r->through,prefix_at(r,x));
}

/* Either the spelling continues or the terminal pays for a new
 * start. Compare both routes on the same letter before dividing.
 * With N < 2^31 observed units and Q = 2^16, every volume is
 * at most 2N²Q. Even the two-route numerator is below 2^237.
 * The direct route needs only two registers. */
/* One-sided upper-tail Empirical Bayes shrinkage (alpha = hold span): dampens
 * positive boosts (rate > one) from rare 1-count typos while preserving negative
 * out-of-domain evidence (rate <= one, already bounded by c->ground) intact
 * (Phase14ScalingProofs.lean: ebUpper_preserves_veto, ebUpper_bounds_boost). */
static size_t relative(Volume root, Volume here, Volume end, Volume next, Volume first, size_t alpha) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    Dividend rate, cap = (Dividend)one * one;
    size_t eff_n = 0;
    if (!end.count) {
        if (!next.count) return one;
        rate = next.paid*here.count*one/((Wide)next.count*here.paid);
        eff_n = next.count;
    } else {
        Wide ways = (Wide)next.count*root.count + (Wide)end.count*first.count;
        if (!ways) return one;
        Dividend joint = (Dividend)next.paid*root.paid + (Dividend)end.paid*first.paid;
        rate = joint*here.count*root.count*one/((Dividend)ways*here.paid*root.paid);
        eff_n = next.count + (end.count < first.count ? end.count : first.count);
    }
    if (rate > cap) rate = cap;
    if (alpha && rate > one)
        rate = ((Dividend)eff_n * rate + (Dividend)alpha * one) / ((Dividend)eff_n + alpha);
    return rate > cap ? (size_t)cap : rate ? (size_t)rate : 1;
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
        c->prompt = nought(k+1,sizeof *c->prompt);
        c->weights = nought(k,sizeof *c->weights);
        c->residue = nought(k+1,sizeof *c->residue);
        for (size_t j = h->prompt_at; j < t->n_seq; j++) locale_observe(t,c,t->seq[j]);
        /* Split the prompt's log-likelihood deficit in half: one half
         * stays anchored as an external prior while the other evolves
         * with the reply, preserving the exact initial posterior at
         * t = 0 and capping self-generated drift without doubling
         * temperature. */
        for (size_t i = 0; i <= k; i++) c->prompt[i] = c->deficit[i] >> 1, c->deficit[i] -= c->prompt[i];
        locale_read(t,c);
    }
    /* lend_said copies the prompt into wrote only at the first
     * closure, possibly after the first locale vote. Count relative
     * to that boundary. The prompt has already paid in full above. */
    size_t reply = h->n_wrote > h->wrote_from ? h->n_wrote-h->wrote_from : 0;
    if (c->followed < reply) {
        /* Anti-self-poisoning: once the prompt earns positive class stake, do not
         * feed zero-support out-of-domain reply tokens back into c->deficit. */
        while (c->followed < reply) {
            size_t u = h->wrote[h->wrote_from+c->followed++];
            if (!c->earned || (u < r->units.n && r->units.total[u] && class_read(&r->units,u,c->weights)))
                locale_observe(t,c,u);
        }
        locale_read(t,c);
    }
    if (!c->earned) return NULL;
    Quota take = {l->m.wave,c->stake,0};
    h->lv->m.accept = quota_take(&take,c->earned);
    if (!h->lv->m.accept) return NULL;
    size_t n = l->m.port_of_len, at = l->places[h->here].at;
    const Runs *tree = &l->runs;
    Volume root = under(r,c,0), here = under(r,c,at);
    if (!here.count) {
        if (!r->edge.count) return NULL;
        c->rate = room_for(c->rate,&c->room,n,sizeof *c->rate);
        for (size_t x = 0; x < n; x++) c->rate[x] = one;
        return apply_pair_veto(h,r,c,edge,n) ? c->rate : NULL;
    }
    size_t u = at ? tree->node[at].n : NONE;
    Volume end = volume(r,c,&r->units,u);
    /* A separator may once have begun a longer unit. Only when
     * the entire retained population ends here is the next
     * decision simply a fresh beginning. */
    if ((edge<t->n_sym && here.count==r->units.total[edge]) || end.count==here.count)
        at = 0, here = root, end = (Volume){0};
    bool changed = false;
    c->rate = room_for(c->rate,&c->room,n,sizeof *c->rate);
    for (size_t x = 0; x < n; x++) c->rate[x] = one;
    bool in_word = at && h->n_cut0 && word_byte(h, tree->node[at].sym);
    Paths path = {0};
    bool veto_only = l->m.unified;
    for (size_t x; (x = advance(tree,at,!at || end.count,&path)) != NONE;) {
        if (x >= n) continue;
        Volume next = under(r,c,at ? path.next : path.first);
        bool oow_word = in_word && word_byte(h, x) && !next.count;
        Volume end_x = oow_word ? (Volume){0} : end;
        Volume first = end_x.count ? under(r,c,path.first) : (Volume){0};
        size_t rate = relative(root,here,end_x,next,first,t->span);
        if (veto_only && rate > one) rate = one;
        c->rate[x] = rate;
        changed |= c->rate[x] != one;
    }
    changed |= apply_pair_veto(h,r,c,edge,n);
    return changed ? c->rate : NULL;
}

/* Stage 35: Unify Locale's one-sided intra-word pair veto with FiberedResonance's live
 * conserved sheet posterior mu_unit (strictly rate <= one, never boosts, never touches
 * separators, conserves W = 2^32 identically: ebUpper_preserves_veto). */
bool locale_veto_drive(Holarchy *h, size_t *drive, size_t np) {
    if (!h || !h->n || !h->res.enabled || !h->res.built || h->res.n_sheets <= 1 || !h->n_cut0 || !np)
        return false;
    const Level *l = &h->lv[0];
    size_t at = l->places[h->here].at, octets = (size_t)1 << CHAR_BIT;
    if (!at || !l->runs.node[at].parent) return false;
    size_t prev = l->runs.node[at].sym;
    if (!word_byte(h, prev)) return false;
    Hold *t = &h->hold;
    if (!t->past.locale) locale_index(h);
    Locale *r = t->past.locale;
    if (!r || !r->classes || !r->edge.count || !r->edge_tot || !r->edge_tot[prev] || r->classes != h->res.n_sheets)
        return false;
    size_t k = r->classes, one = (size_t)1 << HOLD_FRACTION, W = l->m.wave;
    size_t *w = nought(k, sizeof *w);
    size_t sh = (SPAN_PLACES >> 1) - HOLD_FRACTION;
    Wide ground = 0;
    for (size_t b = 0; b < k; b++) {
        size_t mb = h->res.mu_unit[b] >> sh;
        w[b] = mb;
        ground += (Wide)r->distinct[b] * mb;
    }
    if (!ground) { free(w); return false; }
    size_t base = prev * octets, tot_p = r->edge_tot[prev];
    size_t *cx_x = nought(octets, sizeof *cx_x);
    Wide cls_p = class_read(&r->end, prev, w);
    for (size_t x = 0; x < octets; x++)
        if (word_byte(h, x) && r->edge.total[base + x]) {
            cx_x[x] = class_read(&r->edge, base + x, w);
            cls_p += cx_x[x];
        }
    free(w);
    if (!cls_p) { free(cx_x); return false; }
    size_t total = r->total[k];
    Dividend gnd_p = (Dividend)ground * tot_p;
    size_t *scaled = nought(np, sizeof *scaled);
    size_t live = 0;
    Wide sum_w = 0;
    bool changed = false;
    for (size_t p = 0; p < np; p++) {
        if (!drive[p]) continue;
        live++;
        size_t sym = l->m.port_sym[p], rate = one;
        if (sym < octets && word_byte(h, sym)) {
            size_t tx = r->edge.total[base + sym];
            if (tx) {
                size_t cx = cx_x[sym];
                Dividend num = ((Dividend)cx * total + (Dividend)ground * tx) * tot_p;
                Dividend den = ((Dividend)cls_p * total + gnd_p) * tx;
                if (den) {
                    Dividend rat = num * one / den;
                    if (rat < one) rate = rat ? (size_t)rat : 1, changed = true;
                }
            }
        }
        size_t v = (size_t)(((Wide)drive[p] * (Wide)rate) >> HOLD_FRACTION);
        scaled[p] = v ? v : 1;
        sum_w += scaled[p];
    }
    free(cx_x);
    if (changed && live && live <= W && sum_w) {
        size_t budget = W - live, given = 0;
        Wide phase = 0;
        for (size_t p = 0; p < np; p++) {
            if (!drive[p]) continue;
            Wide num = phase + (Wide)budget * scaled[p];
            size_t share = (size_t)(num / sum_w);
            phase = num % sum_w;
            drive[p] = 1 + share;
            given += drive[p];
        }
        if (phase || given != W) refuse("an unbalanced locale veto wave");
    }
    free(scaled);
    return changed;
}
