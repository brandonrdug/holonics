#define _GNU_SOURCE
/* The complete build (docs/THE_LAW.md) on whole numbers: the reference machine (reference/machine.py) with every share a pile.
 *
 * Faces: each symbol is a word of cuts (0 and 1), its path in a tree that glues symbols whose futures agree (Hilbert's
 * distance), placed again each time what she heard doubles. The point: her passage newest first, each symbol by its face.
 * Cells: the nodes of the face tree her point falls in, each holding what followed while it was there; a whole cell ends a face,
 * the cells inside a face are its classes; the tree grows one whole face deeper a visit. The cascade: a pile of M units (M, the
 * symbols she has heard) comes down from the ground; each cell keeps its depth's share by its tallies and passes its width's
 * share of what is above; a cell speaks only once it has done better than what is above it. Membranes: a whole cell also takes
 * from the passages that differ from hers in one older symbol by a symbol of the same smallest class, by permeability (helped
 * against hurt). Units: a unit ends where the width of her face, summed over every depth, peaks; units are heard by a level
 * above, which lends down what followed where it stands. Mouths: each fills by its share every moment; the one that fills first
 * fires and spends M; she hears what she says. Remainders of every division are dealt, largest first, so no unit is lost.
 *
 *   machine strings             the three held strings
 *   machine books PATH AMOUNT   hears AMOUNT letters of a text (its own letters, read from UTF-8), then writes from five prompts
 */
#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define NONE SIZE_MAX
typedef unsigned _BitInt(128) wide;   /* four counts multiplied, when two Hilbert distances are compared */

/* ---- letters: the text's own letters, read from its UTF-8 bytes; a byte's leading ones say how many bytes its letter has ---- */
static size_t ones(unsigned char b) {
    size_t n = 0;
    while (n < CHAR_BIT && (b >> (CHAR_BIT - 1 - n)) % 2) n++;
    return n;
}

/* the letters of bytes t[0..n), into out (room for n); returns how many */
static size_t letters_of(const unsigned char *t, size_t n, size_t *out) {
    size_t k = 0;
    for (size_t i = 0; i < n;) {
        size_t lead = ones(t[i]), len = lead ? lead : 1, x = t[i] % ((size_t)1 << (CHAR_BIT - 1 - (lead < CHAR_BIT ? lead : CHAR_BIT - 1)));
        if (lead == 1 || i + len > n) x = t[i], len = 1;           /* a stray continuation or a cut letter: the byte as it is */
        else
            for (size_t j = 1; j < len; j++) x = (x << (CHAR_BIT - 2)) | t[i + j] % ((size_t)1 << (CHAR_BIT - 2));
        out[k++] = x, i += len;
    }
    return k;
}

/* a letter's UTF-8 bytes into b (room for six); returns how many */
static size_t bytes_of(size_t x, unsigned char *b) {
    const size_t tail = CHAR_BIT - 2, top = (size_t)1 << (CHAR_BIT - 1);
    if (x < top) return b[0] = (unsigned char)x, 1;
    size_t len = 2;
    while (x >= (size_t)1 << (CHAR_BIT - 1 - len + tail * (len - 1))) len++;
    for (size_t j = len; j-- > 1;) b[j] = (unsigned char)(top | x % ((size_t)1 << tail)), x >>= tail;
    size_t lead = (((size_t)1 << len) - 1) << (CHAR_BIT - len);
    b[0] = (unsigned char)(lead | x);
    return len;
}

/* letters into a printable, terminated byte string */
static unsigned char *utf8(const size_t *w, size_t n) {
    unsigned char *b = malloc(6 * n + 1);
    size_t k = 0;
    for (size_t i = 0; i < n; i++) k += bytes_of(w[i], b + k);
    b[k] = 0;
    return b;
}

static void *grow(void *p, size_t *cap, size_t need, size_t each) {
    if (need <= *cap) return p;
    size_t c = *cap ? *cap : 1;
    while (c < need) c += c / 2 + 1;
    p = realloc(p, c * each);
    if (!p) { fprintf(stderr, "machine: out of memory\n"); exit(2); }
    *cap = c;
    return p;
}

typedef struct { size_t sym, count; } Tally;
typedef struct {
    size_t child[2], n, better, worse;
    Tally *t;
    size_t nt, capt;
    bool whole;
} Cell;

typedef struct {
    Cell *cell;
    size_t ncell, capcell;
    size_t nsym, capsym;
    unsigned char **word;         /* each symbol's face, one cut a byte */
    size_t *wlen;
    size_t *past, npast, cappast; /* her passage, newest first, as deep as her cells */
    size_t heard, placed;
    bool places;
    size_t *helped, *hurt, capm;  /* membranes, by (depth, position) */
    size_t mside;
} Level;

static size_t cell_new(Level *L) {
    L->cell = grow(L->cell, &L->capcell, L->ncell + 1, sizeof *L->cell);
    L->cell[L->ncell] = (Cell){{NONE, NONE}, 0, 0, 0, NULL, 0, 0, false};
    return L->ncell++;
}

static void tally_add(Cell *c, size_t s, size_t k) {
    for (size_t i = 0; i < c->nt; i++)
        if (c->t[i].sym == s) { c->t[i].count += k; c->n += k; return; }
    c->t = grow(c->t, &c->capt, c->nt + 1, sizeof *c->t);
    c->t[c->nt++] = (Tally){s, k};
    c->n += k;
}

static size_t tally_of(const Cell *c, size_t s) {
    for (size_t i = 0; i < c->nt; i++)
        if (c->t[i].sym == s) return c->t[i].count;
    return 0;
}

static void level_init(Level *L, bool places) {
    memset(L, 0, sizeof *L);
    L->places = places, L->placed = 1;
    cell_new(L);
    L->cell[0].whole = true;
}

static void place(Level *L, size_t old);

/* A birth. A placed level places every face again, the newborn among them by what has followed it (nothing yet); its cells are
 * carried onto the new faces. A level that is never placed gives the newborn the face of its birth order (the length of its
 * number in unary, then its number), which no later birth changes. */
static size_t born(Level *L) {
    size_t x = L->nsym;
    L->word = grow(L->word, &L->capsym, x + 1, sizeof *L->word);
    size_t c = L->capsym;
    L->wlen = realloc(L->wlen, c * sizeof *L->wlen);
    L->nsym = x + 1;
    if (L->places) {
        L->word[x] = NULL, L->wlen[x] = 0;
        place(L, x);
        return x;
    }
    size_t v = x + 1, bits = 0;
    for (size_t t = v; t; t >>= 1) bits++;
    L->word[x] = malloc(2 * bits), L->wlen[x] = 2 * bits - 1;
    for (size_t i = 0; i + 1 < bits; i++) L->word[x][i] = 0;
    for (size_t i = 0; i < bits; i++) L->word[x][bits - 1 + i] = (unsigned char)((v >> (bits - 1 - i)) & 1);
    return x;
}

/* ---- faces placed: symbols glued closest first by Hilbert's distance between what followed them ---- */
typedef struct { size_t a, b; } Pair;
static Pair most(const size_t *u, const size_t *v, size_t n) {     /* the largest u_k / v_k, as a pair */
    Pair p = {u[0], v[0]};
    for (size_t k = 1; k < n; k++)
        if ((wide)u[k] * p.b > (wide)p.a * v[k]) p = (Pair){u[k], v[k]};
    return p;
}
static Pair apart(const size_t *u, const size_t *v, size_t n) {
    Pair p = most(u, v, n), q = most(v, u, n);
    return (Pair){p.a * q.a, p.b * q.b};
}
static bool nearer(Pair x, Pair y) { return (wide)x.a * y.b < (wide)y.a * x.b; }

typedef struct { size_t left, right, sym; } Node;
static void words_from(Level *L, const Node *tree, size_t at, unsigned char *buf, size_t depth) {
    if (tree[at].sym != NONE) {
        size_t s = tree[at].sym;
        L->word[s] = realloc(L->word[s], depth ? depth : 1), memcpy(L->word[s], buf, depth), L->wlen[s] = depth;
        return;
    }
    buf[depth] = 0, words_from(L, tree, tree[at].left, buf, depth + 1);
    buf[depth] = 1, words_from(L, tree, tree[at].right, buf, depth + 1);
}

/* the whole cell of a passage (newest first), or NONE */
static size_t find(const Level *L, const size_t *ctx, size_t k) {
    size_t c = 0;
    for (size_t j = 0; j < k; j++)
        for (size_t b = 0; b < L->wlen[ctx[j]]; b++)
            if ((c = L->cell[c].child[L->word[ctx[j]][b]]) == NONE) return NONE;
    return c;
}

typedef struct { size_t *ctx, k; Tally *t; size_t nt; size_t better, worse; } Kept;

static void collect(Level *L, size_t c, size_t *ctx, size_t k, size_t at, Kept **kept, size_t *nk, size_t *capk) {
    /* walk down from whole cell c, decoding faces into symbols */
    size_t stack_sym[1];
    (void)stack_sym;
    for (size_t s = 0; s < L->nsym; s++) {
        if (!L->wlen[s]) continue;                 /* a lone symbol's face is empty: it leads nowhere */
        size_t d = c;
        for (size_t b = 0; b < L->wlen[s] && d != NONE; b++) d = L->cell[d].child[L->word[s][b]];
        if (d == NONE || !L->cell[d].whole) continue;
        ctx[k] = s;
        *kept = grow(*kept, capk, *nk + 1, sizeof **kept);
        Kept *e = &(*kept)[(*nk)++];
        e->k = k + 1, e->ctx = malloc((k + 1) * sizeof *e->ctx), memcpy(e->ctx, ctx, (k + 1) * sizeof *ctx);
        e->nt = L->cell[d].nt, e->t = malloc((e->nt ? e->nt : 1) * sizeof *e->t), memcpy(e->t, L->cell[d].t, e->nt * sizeof *e->t);
        e->better = L->cell[d].better, e->worse = L->cell[d].worse;
        collect(L, d, ctx, k + 1, at, kept, nk, capk);
    }
}

static void place(Level *L, size_t old) {
    size_t n = L->nsym;
    if (n < 2) {
        for (size_t s = 0; s < n; s++) if (!L->word[s]) L->word[s] = malloc(1), L->wlen[s] = 0;
        return;
    }
    /* what followed each symbol, +1 each, from its whole cell at depth one */
    size_t *vec = calloc((2 * n) * n, sizeof *vec);
    for (size_t s = 0; s < n; s++) {
        size_t c = s < old ? find(L, &s, 1) : NONE;
        for (size_t k = 0; k < n; k++) vec[s * n + k] = 1 + (c == NONE ? 0 : tally_of(&L->cell[c], k));
    }
    /* keep the old tree's whole cells by their passages, then rebuild on the new faces */
    Kept *kept = NULL;
    size_t nk = 0, capk = 0;
    size_t *ctx = NULL;
    size_t rootn = L->cell[0].nt;
    Tally *roott = malloc((rootn ? rootn : 1) * sizeof *roott);
    memcpy(roott, L->cell[0].t, rootn * sizeof *roott);
    /* depth of passages is bounded by her past; the ctx buffer grows with it */
    ctx = malloc((L->ncell + 1) * sizeof *ctx);   /* no passage is deeper than the cells */
    size_t was = L->nsym;
    L->nsym = old;                                 /* the old faces read the old tree */
    collect(L, 0, ctx, 0, 0, &kept, &nk, &capk);
    L->nsym = was;
    /* glue */
    Node *tree = malloc(2 * n * sizeof *tree);
    size_t *alive = malloc(n * sizeof *alive), nalive = n, next = n;
    for (size_t s = 0; s < n; s++) tree[s] = (Node){NONE, NONE, s}, alive[s] = s;
    while (nalive > 1) {
        size_t bi = 0, bj = 1;
        Pair best = apart(vec + alive[0] * n, vec + alive[1] * n, n);
        for (size_t i = 0; i < nalive; i++)
            for (size_t j = i + 1; j < nalive; j++) {
                Pair d = apart(vec + alive[i] * n, vec + alive[j] * n, n);
                if (nearer(d, best)) best = d, bi = i, bj = j;
            }
        size_t a = alive[bi], b = alive[bj];
        for (size_t k = 0; k < n; k++) vec[next * n + k] = vec[a * n + k] + vec[b * n + k] - 1;
        tree[next] = (Node){a, b, NONE};
        alive[bi] = next, alive[bj] = alive[--nalive];
        next++;
    }
    unsigned char *buf = malloc(2 * n);
    words_from(L, tree, alive[0], buf, 0);
    free(buf), free(tree), free(alive), free(vec);
    /* rebuild the cells */
    for (size_t c = 0; c < L->ncell; c++) free(L->cell[c].t);
    L->ncell = 0;
    cell_new(L);
    L->cell[0].whole = true;
    for (size_t i = 0; i < rootn; i++) tally_add(&L->cell[0], roott[i].sym, roott[i].count);
    free(roott);
    for (size_t e = 0; e < nk; e++) {            /* parents come before children in the order collected */
        Kept *q = &kept[e];
        size_t c = find(L, q->ctx, q->k - 1);
        if (c == NONE) { free(q->ctx), free(q->t); continue; }
        size_t s = q->ctx[q->k - 1];
        for (size_t b = 0; b < L->wlen[s]; b++) {
            unsigned char bit = L->word[s][b];
            if (L->cell[c].child[bit] == NONE) { size_t d = cell_new(L); L->cell[c].child[bit] = d; }
            c = L->cell[c].child[bit];
            for (size_t i = 0; i < q->nt; i++) tally_add(&L->cell[c], q->t[i].sym, q->t[i].count);
        }
        L->cell[c].whole = true, L->cell[c].better = q->better, L->cell[c].worse = q->worse;
        free(q->ctx), free(q->t);
    }
    free(kept), free(ctx);
}

/* ---- the cells on her passage ---- */
typedef struct { size_t cell, depth; bool whole; } Step;

static size_t path(const Level *L, Step **steps, size_t *cap) {
    size_t c = 0, m = 0;
    *steps = grow(*steps, cap, 1, sizeof **steps);
    (*steps)[m++] = (Step){0, 0, true};
    for (size_t j = 0; j < L->npast; j++) {
        size_t s = L->past[j];
        for (size_t b = 0; b < L->wlen[s]; b++) {
            size_t d = L->cell[c].child[L->word[s][b]];
            if (d == NONE) return m;
            c = d;
            *steps = grow(*steps, cap, m + 1, sizeof **steps);
            (*steps)[m++] = (Step){c, j + 1, b + 1 == L->wlen[s]};
        }
    }
    return m;
}

/* the units a whole division leaves short go one each to the largest remainders, the earlier symbol first among equals */
typedef struct { size_t rem, s; } Rem;
static int by_rem(const void *a, const void *b) {
    const Rem *x = a, *y = b;
    if (x->rem != y->rem) return x->rem < y->rem ? 1 : -1;
    return (x->s > y->s) - (x->s < y->s);
}
static void top_up(size_t *out, const size_t *rem, size_t A, size_t sum, size_t M) {
    static Rem *r;
    static size_t capr;
    if (sum >= M) return;
    size_t n = 0;
    r = grow(r, &capr, A + 1, sizeof *r);
    for (size_t s = 0; s < A; s++)
        if (rem[s]) r[n++] = (Rem){rem[s], s};
    qsort(r, n, sizeof *r, by_rem);
    for (size_t i = 0; i < n && sum < M; i++) out[r[i].s]++, sum++;
}

/* new[s] = (c_s M + d above[s]) / (n + d), remainders dealt largest first; the result sums to M */
static void deal(size_t *out, const size_t *above, const Cell *c, size_t M, size_t A, size_t *rem) {
    size_t d = c->nt, n = c->n, sum = 0;
    if (!n) { memcpy(out, above, A * sizeof *out); return; }
    for (size_t s = 0; s < A; s++) {
        size_t num = d * above[s];
        out[s] = num, rem[s] = 0;
    }
    for (size_t i = 0; i < c->nt; i++) out[c->t[i].sym] += c->t[i].count * M;
    for (size_t s = 0; s < A; s++) rem[s] = out[s] % (n + d), out[s] /= n + d, sum += out[s];
    top_up(out, rem, A, sum, M);
}

/* units of M spread by integer weights w (summing to W), remainders largest first */
static void spread(size_t *out, const size_t *w, size_t W, size_t M, size_t A, size_t *rem) {
    size_t sum = 0;
    for (size_t s = 0; s < A; s++) {
        wide x = (wide)w[s] * M;
        out[s] = (size_t)(x / W), rem[s] = (size_t)(x % W), sum += out[s];
    }
    top_up(out, rem, A, sum, M);
}

typedef struct {
    Step *steps;
    size_t nsteps, capsteps;
    size_t *above, *mine, *rem, *mix, *tmp, cap;     /* rows of A, one per step, for the return's judgment */
    size_t *mem, capmem;                            /* membrane tallies merged */
    size_t M, A;
} Work;

static void work_room(Work *w, size_t rows, size_t A) {
    size_t need = (rows + 1) * A;
    if (need > w->cap) {
        w->cap = need + need / 2;
        w->above = realloc(w->above, w->cap * sizeof *w->above);
        w->mine = realloc(w->mine, w->cap * sizeof *w->mine);
    }
    w->rem = grow(w->rem, &w->capmem, A, sizeof *w->rem);
    size_t c2 = w->capmem;
    w->mix = realloc(w->mix, c2 * sizeof *w->mix), w->tmp = realloc(w->tmp, c2 * sizeof *w->tmp);
    w->mem = realloc(w->mem, c2 * sizeof *w->mem);
}

static size_t *perm(Level *L, size_t depth, size_t pos, bool hurt) {
    size_t side = depth + 1;
    if (side > L->mside) {
        size_t ns = side + side / 2 + 1;
        size_t *h = calloc(ns * ns, sizeof *h), *u = calloc(ns * ns, sizeof *u);
        for (size_t i = 0; i < L->mside; i++)
            for (size_t j = 0; j < L->mside; j++) h[i * ns + j] = L->helped[i * L->mside + j], u[i * ns + j] = L->hurt[i * L->mside + j];
        free(L->helped), free(L->hurt), L->helped = h, L->hurt = u, L->mside = ns;
    }
    return hurt ? &L->hurt[depth * L->mside + pos] : &L->helped[depth * L->mside + pos];
}

/* the other symbols of s's smallest class: those whose face shares the longest proper start with s's */
static size_t siblings(const Level *L, size_t s, size_t *out) {
    for (size_t cut = L->wlen[s]; cut-- > 0;) {
        size_t m = 0;
        for (size_t t = 0; t < L->nsym; t++)
            if (t != s && L->wlen[t] >= cut && !memcmp(L->word[t], L->word[s], cut)) out[m++] = t;
        if (m) return m;
    }
    return 0;
}

/* Her expectation over the next symbol, M units dealt over the symbols; ground: units the level above lends, or NULL. */
static void predict(Level *L, Work *w, const size_t *ground, size_t *P) {
    size_t A = L->nsym, M = L->heard + 1;
    w->M = M, w->A = A;
    if (!A) { w->nsteps = 0; return; }
    w->nsteps = path(L, &w->steps, &w->capsteps);
    work_room(w, w->nsteps, A);
    size_t *flat = w->tmp;
    for (size_t s = 0; s < A; s++) flat[s] = 1;
    size_t *above = w->above;
    if (L->places) {                                 /* the flat ground, and half of it the level above's */
        if (ground) {
            for (size_t s = 0; s < A; s++) flat[s] = 1;
            size_t *a = w->mix;
            spread(a, flat, A, M, A, w->rem);
            for (size_t s = 0; s < A; s++) flat[s] = a[s] + ground[s];
            spread(above, flat, 2 * M, M, A, w->rem);
        } else spread(above, flat, A, M, A, w->rem);
    } else memset(above, 0, A * sizeof *above);
    size_t *sibs = malloc((A + 1) * sizeof *sibs);
    for (size_t i = 0; i < w->nsteps; i++) {
        Step st = w->steps[i];
        Cell *c = &L->cell[st.cell];
        size_t *ab = w->above + i * A, *mn = w->mine + i * A;
        if (i) memcpy(ab, w->above + (i - 1) * A, 0);   /* above of step i was set at the end of step i - 1 */
        if (st.whole && st.depth >= 2) {               /* membranes across one older symbol */
            size_t *weights = w->mix, W = M;
            for (size_t s = 0; s < A; s++) weights[s] = ab[s];
            size_t *ctx = malloc(st.depth * sizeof *ctx);
            memcpy(ctx, L->past, st.depth * sizeof *ctx);
            bool any = false;
            for (size_t j = 1; j < st.depth; j++) {
                size_t ns = siblings(L, L->past[j], sibs), tot = 0;
                memset(w->mem, 0, A * sizeof *w->mem);
                for (size_t q = 0; q < ns; q++) {
                    ctx[j] = sibs[q];
                    size_t d = find(L, ctx, st.depth);
                    if (d == NONE) continue;
                    for (size_t t = 0; t < L->cell[d].nt; t++) w->mem[L->cell[d].t[t].sym] += L->cell[d].t[t].count, tot += L->cell[d].t[t].count;
                }
                ctx[j] = L->past[j];
                if (!tot) continue;
                size_t h = *perm(L, st.depth, j, false) + 1, b = *perm(L, st.depth, j, true) + 1;
                size_t wt = (size_t)((wide)h * M / (h + b));
                size_t *mm = w->rem;    /* the membrane's units, by its tallies */
                (void)mm;
                for (size_t s = 0; s < A; s++) weights[s] += (size_t)((wide)w->mem[s] * wt / tot);
                W += wt, any = true;
            }
            free(ctx);
            if (any) {
                W = 0;
                for (size_t s = 0; s < A; s++) W += weights[s];
                spread(ab, weights, W, M, A, w->rem);
            }
        }
        deal(mn, ab, c, M, A, w->rem);
        size_t *next = w->above + (i + 1) * A;
        bool speaks = i == 0 || c->better > c->worse;
        memcpy(next, speaks ? mn : ab, A * sizeof *next);
    }
    free(sibs);
    memcpy(P, w->above + w->nsteps * A, A * sizeof *P);
}

/* The return: what came is taken in on every cell of her passage; the tree grows one whole face deeper; cells and membranes are
 * judged by what came. */
static void hear(Level *L, Work *w, size_t x, bool judged) {
    size_t A = w->A;
    if (judged && x < A)
        for (size_t i = 0; i < w->nsteps; i++) {
            Cell *c = &L->cell[w->steps[i].cell];
            size_t mine = w->mine[i * A + x], ab = w->above[i * A + x];
            if (mine > ab) c->better++;
            else if (mine < ab) c->worse++;
        }
    if (judged && x < A)                         /* membranes: helped where what the siblings saw gave x more than her cell did */
        for (size_t i = 0; i < w->nsteps; i++) {
            Step st = w->steps[i];
            if (!st.whole || st.depth < 2) continue;
            Cell *c = &L->cell[st.cell];
            size_t *ctx = malloc(st.depth * sizeof *ctx), *sibs = malloc((L->nsym + 1) * sizeof *sibs);
            memcpy(ctx, L->past, st.depth * sizeof *ctx);
            for (size_t j = 1; j < st.depth; j++) {
                size_t ns = siblings(L, L->past[j], sibs), on = 0, tot = 0;
                for (size_t q = 0; q < ns; q++) {
                    ctx[j] = sibs[q];
                    size_t d = find(L, ctx, st.depth);
                    if (d != NONE) on += tally_of(&L->cell[d], x), tot += L->cell[d].n;
                }
                ctx[j] = L->past[j];
                if (!tot) continue;
                if ((wide)on * c->n > (wide)tally_of(c, x) * tot) (*perm(L, st.depth, j, false))++;
                else (*perm(L, st.depth, j, true))++;
            }
            free(ctx), free(sibs);
        }
    /* taken in, and one whole face deeper where the passage goes past the tree */
    size_t c = 0;
    tally_add(&L->cell[0], x, 1);
    for (size_t j = 0; j < L->npast; j++) {
        size_t s = L->past[j];
        bool made = false;
        for (size_t b = 0; b < L->wlen[s]; b++) {
            unsigned char bit = L->word[s][b];
            if (L->cell[c].child[bit] == NONE) { size_t d = cell_new(L); L->cell[c].child[bit] = d; made = true; }
            c = L->cell[c].child[bit];
            tally_add(&L->cell[c], x, 1);
        }
        L->cell[c].whole = true;
        if (made) break;
    }
    /* her passage, as deep as her cells and one more */
    size_t depth = 0;
    for (size_t j = 0, d = 0; j < L->npast; j++) {
        size_t s = L->past[j];
        for (size_t b = 0; b < L->wlen[s] && d != NONE; b++) d = L->cell[d].child[L->word[s][b]];
        if (d == NONE) break;
        depth = j + 1;
    }
    L->past = grow(L->past, &L->cappast, depth + 2, sizeof *L->past);
    memmove(L->past + 1, L->past, depth * sizeof *L->past);
    L->past[0] = x, L->npast = depth + 1;
    L->heard++;
    if (L->places && L->heard >= 2 * L->placed) L->placed = L->heard, place(L, L->nsym);
}

/* her face's width summed over every depth: on each whole cell of her passage, how many different symbols followed */
static size_t width(const Level *L, Work *w) {
    Step *steps = NULL;
    size_t cap = 0, m = path(L, &steps, &cap), sum = 0;
    for (size_t i = 0; i < m; i++)
        if (steps[i].whole) sum += L->cell[steps[i].cell].nt;
    free(steps);
    (void)w;
    return sum;
}

/* ---- the two levels ---- */
typedef struct {
    Level low, high;
    Work wl, wh;
    size_t *of; size_t nof, capof;                   /* the low level's symbols: letters */
    size_t *upool; size_t nup, capup;                 /* units' letters */
    size_t *uat, *ulen, nu, capu;                     /* each unit's place in the pool */
    size_t *unit; size_t nunit, capunit;              /* the unit she is inside */
    size_t wd[3], nwd;
    size_t *ground, capg;
    bool lends;
} Machine;

static void level_free(Level *L) {
    for (size_t c = 0; c < L->ncell; c++) free(L->cell[c].t);
    for (size_t x = 0; x < L->nsym; x++) free(L->word[x]);
    free(L->cell), free(L->word), free(L->wlen), free(L->past), free(L->helped), free(L->hurt);
}

static void work_free(Work *w) { free(w->steps), free(w->above), free(w->mine), free(w->rem), free(w->mix), free(w->tmp), free(w->mem); }

static void machine_free(Machine *m) {
    level_free(&m->low), level_free(&m->high), work_free(&m->wl), work_free(&m->wh);
    free(m->of), free(m->upool), free(m->uat), free(m->ulen), free(m->unit), free(m->ground);
}

static void machine_init(Machine *m) {
    memset(m, 0, sizeof *m);
    level_init(&m->low, true), level_init(&m->high, false);
}

static size_t letter(Machine *m, size_t ch, bool make) {
    for (size_t i = 0; i < m->nof; i++)
        if (m->of[i] == ch) return i;
    if (!make) return NONE;
    m->of = grow(m->of, &m->capof, m->nof + 1, sizeof *m->of);
    m->of[m->nof++] = ch;
    born(&m->low);
    return m->nof - 1;
}

static size_t unit_id(Machine *m, const size_t *u, size_t n) {
    for (size_t i = 0; i < m->nu; i++)
        if (m->ulen[i] == n && !memcmp(m->upool + m->uat[i], u, n * sizeof *u)) return i;
    m->upool = grow(m->upool, &m->capup, m->nup + n, sizeof *m->upool);
    memcpy(m->upool + m->nup, u, n * sizeof *u);
    size_t c0 = m->capu;
    m->uat = grow(m->uat, &m->capu, m->nu + 1, sizeof *m->uat);
    m->ulen = realloc(m->ulen, m->capu * sizeof *m->ulen);
    (void)c0;
    m->uat[m->nu] = m->nup, m->ulen[m->nu] = n, m->nup += n;
    born(&m->high);
    return m->nu++;
}

/* the level above lends what followed where it stands, as the next letter of the unit she is inside */
static void lend(Machine *m) {
    Level *H = &m->high;
    size_t A = m->low.nsym;
    m->ground = grow(m->ground, &m->capg, A + 1, sizeof *m->ground);
    memset(m->ground, 0, (A + 1) * sizeof *m->ground);
    m->lends = false;
    Step *steps = NULL;
    size_t cap = 0, k = path(H, &steps, &cap), deep = 0;
    for (size_t i = 0; i < k; i++)
        if (steps[i].whole) deep = steps[i].cell;
    free(steps);
    Cell *c = &H->cell[deep];
    size_t tot = 0;
    for (size_t i = 0; i < c->nt; i++) {
        size_t u = c->t[i].sym, n = m->ulen[u];
        const size_t *s = m->upool + m->uat[u];
        if (n > m->nunit && !memcmp(s, m->unit, m->nunit * sizeof *s)) {
            size_t x = letter(m, s[m->nunit], false);
            if (x != NONE) m->ground[x] += c->t[i].count, tot += c->t[i].count;
        }
    }
    if (tot) {
        size_t M = m->low.heard + 1, *g = malloc((A + 1) * sizeof *g), *rem = malloc((A + 1) * sizeof *rem);
        spread(g, m->ground, tot, M, A, rem);
        memcpy(m->ground, g, A * sizeof *g), free(g), free(rem);
        m->lends = true;
    }
}

static void expect(Machine *m, size_t *P) { predict(&m->low, &m->wl, m->lends ? m->ground : NULL, P); }

static void listen_one(Machine *m, size_t ch, bool judged) {
    size_t x = letter(m, ch, true);
    if (x >= m->wl.A) judged = false;
    hear(&m->low, &m->wl, x, judged);
    m->unit = grow(m->unit, &m->capunit, m->nunit + 1, sizeof *m->unit);
    m->unit[m->nunit++] = ch;
    size_t wv = width(&m->low, &m->wl);
    if (m->nwd == 3) m->wd[0] = m->wd[1], m->wd[1] = m->wd[2], m->wd[2] = wv;
    else m->wd[m->nwd++] = wv;
    if (m->nwd == 3 && m->wd[1] > m->wd[0] && m->wd[1] >= m->wd[2] && m->nunit > 1) {   /* her width peaked a moment ago */
        size_t u = unit_id(m, m->unit, m->nunit - 1);
        size_t *Ph = malloc((m->high.nsym + 1) * sizeof *Ph);
        predict(&m->high, &m->wh, NULL, Ph);
        hear(&m->high, &m->wh, u, true);
        free(Ph);
        m->unit[0] = m->unit[m->nunit - 1], m->nunit = 1;
    }
    lend(m);
}

/* ---- readings ---- */
static const unsigned char *heard_text;
static size_t heard_n;

/* the longest run of letters from w[i] also found in what she heard (UTF-8 never matches inside a letter) */
static size_t longest_at(const size_t *w, size_t n, size_t i) {
    size_t k = 1;
    for (; i + k <= n; k++) {
        unsigned char *b = utf8(w + i, k);
        bool found = memmem(heard_text, heard_n, b, strlen((char *)b)) != NULL;
        free(b);
        if (!found) break;
    }
    return k > 1 ? k - 1 : 1;
}

static void pieces(const size_t *w, size_t n, size_t *longest, size_t *inlong) {
    *longest = 0, *inlong = 0;
    for (size_t i = 0; i < n;) {
        size_t k = longest_at(w, n, i);
        if (k > *longest) *longest = k;
        if (k >= 20) *inlong += k;
        i += k;
    }
}

static void write_from(Machine *m, const char *prompt, size_t most, size_t *out) {
    size_t *P = NULL, capP = 0;
    for (const char *c = prompt; *c; c++) {
        P = grow(P, &capP, m->low.nsym + 1, sizeof *P);
        expect(m, P);
        listen_one(m, (size_t)(unsigned char)*c, true);
    }
    size_t *acc = calloc(m->low.nsym + 1, sizeof *acc), capacc = m->low.nsym + 1;
    for (size_t t = 0; t < most; t++) {
        size_t A = m->low.nsym;
        P = grow(P, &capP, A + 1, sizeof *P);
        acc = grow(acc, &capacc, A + 1, sizeof *acc);
        expect(m, P);
        size_t M = m->low.heard + 1, win = NONE;
        for (size_t s = 0; s < A; s++) {          /* the mouth that fills first, each filling by its share */
            if (!P[s]) continue;
            if (win == NONE || (wide)(M - acc[s]) * P[win] < (wide)(M - acc[win]) * P[s]) win = s;
        }
        size_t need = M - acc[win];                /* the others fill for as long, the whole part of it kept */
        for (size_t s = 0; s < A; s++)
            if (s != win) acc[s] += (size_t)((wide)P[s] * need / P[win]);
        acc[win] = 0;                              /* it fired and spent what filled it */
        out[t] = m->of[win];
        listen_one(m, m->of[win], true);
    }
    free(P), free(acc);
}

static const char *const prompts[] = {" said ", "I was ", " the ", "He ", "It was a "};

static int strings(void) {
    static const char *const texts[] = {"abc", "abcb", "copy this string whole, please. "};
    static const char *const starts[] = {"a", "a", "c"};
    for (size_t i = 0; i < sizeof texts / sizeof *texts; i++) {
        Machine m;
        machine_init(&m);
        size_t *P = NULL, cap = 0, len = strlen(texts[i]);
        for (size_t k = 0; k < 8; k++)
            for (const char *c = texts[i]; *c; c++) {
                P = grow(P, &cap, m.low.nsym + 1, sizeof *P);
                expect(&m, P);
                listen_one(&m, (size_t)(unsigned char)*c, true);
            }
        size_t most = 2 * len + 8, *out = malloc(most * sizeof *out);
        write_from(&m, starts[i], most, out);
        size_t on = 0, from = (size_t)(strchr(texts[i], starts[i][0]) - texts[i]) + 1;
        for (size_t t = 0; t < most; t++) on += out[t] == (size_t)(unsigned char)texts[i][(from + t) % len];
        unsigned char *b = utf8(out, most);
        printf("'%s' x8 prompt '%s': wrote '%s'  on the string %zu/%zu\n", texts[i], starts[i], b, on, most);
        free(b), free(out), free(P), machine_free(&m);
    }
    return 0;
}

static int books(const char *path, size_t want) {
    FILE *f = fopen(path, "rb");
    if (!f) return fprintf(stderr, "machine: %s: cannot read\n", path), 1;
    unsigned char *text = NULL;
    size_t size = 0, cap = 0;
    for (int c, space = 0; (c = fgetc(f)) != EOF;) {
        int white = c == ' ' || c == '\n' || c == '\r' || c == '\t';
        if (white && space) continue;
        space = white;
        text = grow(text, &cap, size + 1, 1);
        text[size++] = white ? ' ' : (unsigned char)c;
    }
    fclose(f);
    size_t *lt = malloc((size ? size : 1) * sizeof *lt), nl = letters_of(text, size, lt);
    size_t n = want < nl ? want : nl, fifth = n / 5 ? n / 5 : 1;
    Machine m;
    machine_init(&m);
    size_t *P = NULL, capP = 0;
    size_t on = 0, all = 0, t0 = (size_t)time(NULL);
    for (size_t t = 0; t < n; t++) {
        P = grow(P, &capP, m.low.nsym + 1, sizeof *P);
        expect(&m, P);
        size_t x = letter(&m, lt[t], false);
        if (x != NONE && x < m.wl.A) on += P[x], all += m.wl.M;
        listen_one(&m, lt[t], true);
        if ((t + 1) % fifth == 0) {
            printf("to %zu: her share on what came %zu in a hundred; units above %zu; cells %zu; %zu s\n", t + 1,
                   all ? (size_t)((wide)on * 100 / all) : 0, m.nu, m.low.ncell, (size_t)time(NULL) - t0);
            fflush(stdout);
            on = all = 0;
        }
    }
    unsigned char *heard = utf8(lt, n);
    heard_text = heard, heard_n = strlen((char *)heard);
    for (size_t p = 0; p < sizeof prompts / sizeof *prompts; p++) {
        fflush(stdout);
        pid_t pid = fork();
        if (pid == 0) {                       /* a copy of her, written from the prompt; the parent keeps her as she was */
            size_t out[200], lo, il;
            write_from(&m, prompts[p], 200, out);
            pieces(out, 200, &lo, &il);
            unsigned char *b = utf8(out, 200);
            printf("'%s' -> '%s'\n   longest piece heard %zu, in pieces of 20 or more %zu/200\n", prompts[p], b, lo, il);
            fflush(stdout);
            _exit(0);
        }
        waitpid(pid, NULL, 0);
    }
    printf("units above, the first 40 born:");
    for (size_t u = 0; u < m.nu && u < 40; u++) {
        unsigned char *b = utf8(m.upool + m.uat[u], m.ulen[u]);
        printf(" [%s]", b), free(b);
    }
    printf("\n");
    machine_free(&m), free(P), free(text), free(lt), free(heard);
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "strings")) return strings();
    if (argc == 4 && !strcmp(argv[1], "books")) return books(argv[2], (size_t)strtoull(argv[3], NULL, 10));
    fprintf(stderr, "usage: machine strings | machine books PATH AMOUNT\n");
    return 2;
}
