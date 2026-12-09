#define _GNU_SOURCE
/* The complete build (docs/THE_LAW.md) on whole numbers: the reference machine (reference/machine.py) with every share a pile.
 *
 * Faces: each symbol is a word of cuts (0 and 1), its path in a tree that glues symbols whose futures agree (Hilbert's
 * distance), placed again each time what she heard doubles; a symbol born between placings has no face until the next, and her
 * passage ends at it. The point: her passage newest first, each symbol by its face. Cells: the nodes of the face tree her point
 * falls in, each holding what followed while it was there; a whole cell ends a face, the cells inside a face are its classes;
 * the tree grows one whole face deeper a visit, and re-placing carries every cell onto the new faces. The cascade: M units (M, one more than the symbols she has heard) are dealt from her deepest cell up; each cell
 * that speaks keeps n/(n + d) of what reaches it by its tallies, and a cell speaks only once it has done better than what is
 * above it. Membranes: a whole cell's neighbours are the passages that end as hers does and began with a symbol of the oldest
 * one's smallest class; through a membrane whose permeability is what it helped against what it hurt, they take their part.
 * Units: a unit ends where the width of her face, summed over every depth, peaks; units are heard by a level above, which lends
 * down what followed where it stands. Mouths: each fills by its share every moment; the one that fills first fires and spends
 * M; she hears what she says. Remainders of every division are dealt, largest first, so no unit is lost.
 *
 *   machine strings             the three held strings
 *   machine books PATH AMOUNT [CELLS]   hears AMOUNT letters of a text (its own letters, read from UTF-8), then writes from five
 *                                       prompts; with CELLS, her body holds at most that many cells a level and sleeps when full
 */
#include <limits.h>
#include <stdbool.h>
#include <stdckdint.h>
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

typedef struct { size_t child[2], sym; } Fnode;   /* the faces' own tree: a leaf is the symbol whose face ends there */

typedef struct {
    Cell *cell;
    size_t ncell, capcell;
    size_t nsym, capsym;
    unsigned char **word;         /* each symbol's face, one cut a byte */
    size_t *wlen;
    Fnode *fn;
    size_t nfn, capfn;
    size_t *past, npast, cappast; /* her passage, newest first, as deep as her cells */
    size_t heard, placed;
    size_t body, sleeps;          /* the most cells she holds (nought: no bound), and how often she has slept */
    bool places;
    size_t *helped, *hurt, capm;  /* membranes, by the depth of the cell they open onto */
} Level;

static size_t cell_new(Level *L) {
    L->cell = grow(L->cell, &L->capcell, L->ncell + 1, sizeof *L->cell);
    L->cell[L->ncell] = (Cell){{NONE, NONE}, 0, 0, 0, NULL, 0, 0, false};
    return L->ncell++;
}

/* a tally moves one place forward when it passes the one before it, so the often-heard are found first */
static void tally_add(Cell *c, size_t s, size_t k) {
    c->n += k;
    for (size_t i = 0; i < c->nt; i++)
        if (c->t[i].sym == s) {
            c->t[i].count += k;
            if (i && c->t[i].count > c->t[i - 1].count) {
                Tally z = c->t[i];
                c->t[i] = c->t[i - 1], c->t[i - 1] = z;
            }
            return;
        }
    c->t = grow(c->t, &c->capt, c->nt + 1, sizeof *c->t);
    c->t[c->nt++] = (Tally){s, k};
}

static size_t tally_of(const Cell *c, size_t s) {
    for (size_t i = 0; i < c->nt; i++)
        if (c->t[i].sym == s) return c->t[i].count;
    return 0;
}

static size_t fnode_new(Level *L) {
    L->fn = grow(L->fn, &L->capfn, L->nfn + 1, sizeof *L->fn);
    L->fn[L->nfn] = (Fnode){{NONE, NONE}, NONE};
    return L->nfn++;
}

static void face_insert(Level *L, size_t s) {
    size_t at = 0;
    for (size_t b = 0; b < L->wlen[s]; b++) {
        unsigned char bit = L->word[s][b];
        if (L->fn[at].child[bit] == NONE) {
            size_t d = fnode_new(L);
            L->fn[at].child[bit] = d;
        }
        at = L->fn[at].child[bit];
    }
    L->fn[at].sym = s;
}

static void level_init(Level *L, bool places) {
    memset(L, 0, sizeof *L);
    L->places = places, L->placed = 1;
    cell_new(L);
    L->cell[0].whole = true;
    fnode_new(L);
}

/* A birth. On a placed level the newborn has no face until the faces are next placed (when what she heard doubles), and her
 * passage ends where it meets it. A level that is never placed gives the newborn the face of its birth order (the length of its
 * number in unary, then its number), which no later birth changes. */
static size_t born(Level *L) {
    size_t x = L->nsym;
    L->word = grow(L->word, &L->capsym, x + 1, sizeof *L->word);
    L->wlen = realloc(L->wlen, L->capsym * sizeof *L->wlen);
    L->nsym = x + 1;
    if (L->places) {
        L->word[x] = malloc(1), L->wlen[x] = 0;
        return x;
    }
    size_t v = x + 1, bits = 0;
    for (size_t t = v; t; t >>= 1) bits++;
    L->word[x] = malloc(2 * bits), L->wlen[x] = 2 * bits - 1;
    for (size_t i = 0; i + 1 < bits; i++) L->word[x][i] = 0;
    for (size_t i = 0; i < bits; i++) L->word[x][bits - 1 + i] = (unsigned char)((v >> (bits - 1 - i)) & 1);
    face_insert(L, x);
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

/* The old tree's cells carried onto the new faces, walking the old tree once with the old faces' tree beside it: each whole cell
 * goes, with its tallies, to the end of its symbol's new face under its passage's new cell; the cells inside a face are
 * rebuilt as the sums of the whole cells under them. */
static void carry(Level *L, Cell *old, const Fnode *of, size_t oc, size_t tn, size_t nc) {
    for (unsigned char b = 0; b < 2; b++) {
        size_t d = old[oc].child[b], t2 = d == NONE ? NONE : of[tn].child[b];
        if (t2 == NONE) continue;
        if (of[t2].sym == NONE) {
            carry(L, old, of, d, t2, nc);
            continue;
        }
        size_t s = of[t2].sym, c = nc;
        for (size_t i = 0; i < L->wlen[s]; i++) {
            unsigned char bit = L->word[s][i];
            if (L->cell[c].child[bit] == NONE) {
                size_t e = cell_new(L);
                L->cell[c].child[bit] = e;
            }
            c = L->cell[c].child[bit];
            if (i + 1 < L->wlen[s])
                for (size_t k = 0; k < old[d].nt; k++) tally_add(&L->cell[c], old[d].t[k].sym, old[d].t[k].count);
        }
        Cell *e = &L->cell[c];                    /* a face ends nowhere inside another, so this cell is new */
        e->t = old[d].t, e->nt = old[d].nt, e->capt = old[d].capt, e->n = old[d].n;
        e->whole = true, e->better = old[d].better, e->worse = old[d].worse;
        old[d].t = NULL;
        carry(L, old, of, d, 0, c);
    }
}

/* the whole cell of a passage (newest first), or NONE */
static size_t find(const Level *L, const size_t *ctx, size_t k) {
    size_t c = 0;
    for (size_t j = 0; j < k; j++) {
        if (!L->wlen[ctx[j]]) return NONE;
        for (size_t b = 0; b < L->wlen[ctx[j]]; b++)
            if ((c = L->cell[c].child[L->word[ctx[j]][b]]) == NONE) return NONE;
    }
    return c;
}

static void place(Level *L) {
    size_t n = L->nsym;
    if (n < 2) return;
    /* what followed each symbol, +1 each, from its whole cell at depth one */
    size_t *vec = calloc((2 * n) * n, sizeof *vec);
    for (size_t s = 0; s < n; s++) {
        size_t c = find(L, &s, 1);
        for (size_t k = 0; k < n; k++) vec[s * n + k] = 1 + (c == NONE ? 0 : tally_of(&L->cell[c], k));
    }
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
    /* the new faces, and the old cells carried onto them */
    Fnode *of = L->fn;
    L->fn = NULL, L->nfn = L->capfn = 0;
    unsigned char *buf = malloc(2 * n);
    words_from(L, tree, alive[0], buf, 0);
    free(buf), free(tree), free(alive), free(vec);
    fnode_new(L);
    for (size_t s = 0; s < n; s++) face_insert(L, s);
    Cell *old = L->cell;
    size_t nold = L->ncell;
    L->cell = NULL, L->ncell = L->capcell = 0;
    cell_new(L);
    L->cell[0] = old[0], L->cell[0].child[0] = L->cell[0].child[1] = NONE, old[0].t = NULL;
    carry(L, old, of, 0, 0, 0);
    for (size_t c = 0; c < nold; c++) free(old[c].t);
    free(old), free(of);
}

/* ---- the cells on her passage ---- */
typedef struct { size_t cell, depth, bit; bool whole; } Step;   /* bit: how far into the face of symbol depth - 1 */

static size_t path(const Level *L, Step **steps, size_t *cap) {
    size_t c = 0, m = 0;
    *steps = grow(*steps, cap, 1, sizeof **steps);
    (*steps)[m++] = (Step){0, 0, 0, true};
    for (size_t j = 0; j < L->npast; j++) {
        size_t s = L->past[j];
        if (!L->wlen[s]) return m;                 /* a symbol not yet placed: her passage ends at it */
        for (size_t b = 0; b < L->wlen[s]; b++) {
            size_t d = L->cell[c].child[L->word[s][b]];
            if (d == NONE) return m;
            c = d;
            *steps = grow(*steps, cap, m + 1, sizeof **steps);
            (*steps)[m++] = (Step){c, j + 1, b + 1, b + 1 == L->wlen[s]};
        }
    }
    return m;
}

/* ---- dealing: K units over weights, each its whole part; the units left over go one each to the largest remainders, the
 * earlier symbol first among equals ---- */
typedef struct { size_t rem, s; } Rem;
static int by_rem(const void *a, const void *b) {
    const Rem *x = a, *y = b;
    if (x->rem != y->rem) return x->rem < y->rem ? 1 : -1;
    return (x->s > y->s) - (x->s < y->s);
}

static void give_left(size_t *P, Rem *r, size_t n, size_t left) {
    if (!left) return;
    if (left * left < n) {                        /* few left: find each in turn */
        for (size_t k = 0; k < left; k++) {
            size_t b = NONE;
            for (size_t i = 0; i < n; i++)
                if (r[i].rem && (b == NONE || by_rem(&r[i], &r[b]) < 0)) b = i;
            P[r[b].s]++, r[b].rem = 0;
        }
        return;
    }
    qsort(r, n, sizeof *r, by_rem);
    for (size_t i = 0; i < left; i++) P[r[i].s]++;
}

/* a b / c and its remainder, in a word when a b fits one */
static size_t muldiv(size_t a, size_t b, size_t c, size_t *r) {
    size_t q;
    if (!ckd_mul(&q, a, b)) return *r = q % c, q / c;
    wide p = (wide)a * b;
    return *r = (size_t)(p % c), (size_t)(p / c);
}

typedef struct {
    Step *steps;
    size_t nsteps, capsteps;
    bool settled;                                   /* the steps are her passage's as it stands */
    bool *speak;
    size_t capspeak;
    size_t *mfirst, *mnum, *mtot, *mwt, capmi;      /* each step's membrane: its neighbour cells, their sum, its weight */
    size_t *mcell, nmcell, capmcell;
    size_t *wc, capwc;                              /* her whole cells by depth */
    size_t *sib, capsib, *fst, capfst, *fnodes, capfnodes;
    size_t *mix, capmix, *touched, captouched;      /* a membrane's neighbours' tallies, merged */
    Rem *rem;
    size_t caprem;
    const size_t *lent;                             /* what the level above lends, and its sum */
    size_t lentot, M, A;
} Work;

/* K units dealt over a cell's tallies (summing to n), into P */
static void share_tallies(size_t *P, const Tally *t, size_t nt, size_t n, size_t K, Work *w) {
    if (!K || !n) return;
    w->rem = grow(w->rem, &w->caprem, nt + 1, sizeof *w->rem);
    size_t sum = 0;
    for (size_t i = 0; i < nt; i++) {
        size_t r, q = muldiv(K, t[i].count, n, &r);
        P[t[i].sym] += q, sum += q;
        w->rem[i] = (Rem){r, t[i].sym};
    }
    give_left(P, w->rem, nt, K - sum);
}

/* K units dealt over weights wt[0..A) summing to W, into P */
static void share_dense(size_t *P, const size_t *wt, size_t A, wide W, size_t K, Work *w) {
    if (!K || !W) return;
    w->rem = grow(w->rem, &w->caprem, A + 1, sizeof *w->rem);
    size_t sum = 0;
    for (size_t s = 0; s < A; s++) {
        wide q = (wide)K * wt[s];
        P[s] += (size_t)(q / W), sum += (size_t)(q / W);
        w->rem[s] = (Rem){(size_t)(q % W), s};
    }
    give_left(P, w->rem, A, K - sum);
}

static size_t *perm(Level *L, size_t depth, bool hurt) {
    if (depth + 1 > L->capm) {
        size_t was = L->capm, now = depth + 1 + (depth + 1) / 2;
        L->helped = realloc(L->helped, now * sizeof *L->helped), L->hurt = realloc(L->hurt, now * sizeof *L->hurt);
        for (size_t i = was; i < now; i++) L->helped[i] = L->hurt[i] = 0;
        L->capm = now;
    }
    return hurt ? &L->hurt[depth] : &L->helped[depth];
}

/* the other symbols of s's smallest class: those whose face shares the longest proper start with s's */
static size_t siblings(const Level *L, size_t s, Work *w) {
    size_t wl = L->wlen[s], at = 0;
    if (!wl) return 0;
    w->fnodes = grow(w->fnodes, &w->capfnodes, wl + 1, sizeof *w->fnodes);
    for (size_t b = 0; b < wl; b++) w->fnodes[b] = at, at = L->fn[at].child[L->word[s][b]];
    for (size_t cut = wl; cut-- > 0;) {
        size_t other = L->fn[w->fnodes[cut]].child[1 - L->word[s][cut]], m = 0, top = 0;
        if (other == NONE) continue;
        w->fst = grow(w->fst, &w->capfst, top + 1, sizeof *w->fst);
        w->fst[top++] = other;
        while (top) {
            size_t v = w->fst[--top];
            if (L->fn[v].sym != NONE) {
                w->sib = grow(w->sib, &w->capsib, m + 1, sizeof *w->sib);
                w->sib[m++] = L->fn[v].sym;
            }
            for (unsigned char b = 0; b < 2; b++)
                if (L->fn[v].child[b] != NONE) {
                    w->fst = grow(w->fst, &w->capfst, top + 1, sizeof *w->fst);
                    w->fst[top++] = L->fn[v].child[b];
                }
        }
        return m;
    }
    return 0;
}

/* The ground: on a placed level each symbol alike, and when the level above lends, half of it the level above's; as a weight
 * of each symbol over the ground's sum. */
static wide ground_of(const Level *L, const Work *w, size_t s) {
    if (!L->places) return 0;
    return w->lent ? (wide)w->lentot + (wide)w->A * w->lent[s] : 1;
}
static wide ground_sum(const Level *L, const Work *w) {
    if (!L->places) return 0;
    return w->lent ? (wide)2 * w->A * w->lentot : w->A;
}

/* Her expectation over the next symbol: M units (M, one more than she has heard) dealt from her deepest cell up. Each cell
 * that speaks keeps n/(n + d) of what reaches it, by its tallies (n of them, d different); the membrane beside a whole cell
 * takes its permeability's part, by its neighbours' tallies; the rest goes up; the ground takes what reaches it. Who speaks
 * and the membranes are set first; P may be NULL, when only the judgment of what comes is wanted. lent: units the level above
 * lends (summing to lentot), or NULL. */
static void predict(Level *L, Work *w, const size_t *lent, size_t lentot, size_t *P) {
    size_t A = L->nsym, M = L->heard + 1;
    w->M = M, w->A = A, w->lent = lentot ? lent : NULL, w->lentot = lentot;
    if (!w->settled) w->nsteps = path(L, &w->steps, &w->capsteps), w->settled = true;
    size_t S = w->nsteps;
    w->speak = grow(w->speak, &w->capspeak, S, sizeof *w->speak);
    size_t had = w->capmi;
    w->mfirst = grow(w->mfirst, &w->capmi, S, sizeof *w->mfirst);
    if (w->capmi != had) {
        w->mnum = realloc(w->mnum, w->capmi * sizeof *w->mnum), w->mtot = realloc(w->mtot, w->capmi * sizeof *w->mtot);
        w->mwt = realloc(w->mwt, w->capmi * sizeof *w->mwt);
    }
    w->nmcell = 0;
    for (size_t i = 0; i < S; i++) {
        Step st = w->steps[i];
        Cell *c = &L->cell[st.cell];
        w->speak[i] = i == 0 || c->better > c->worse;
        w->mfirst[i] = w->nmcell, w->mnum[i] = 0, w->mtot[i] = 0, w->mwt[i] = 0;
        if (!st.whole) continue;
        w->wc = grow(w->wc, &w->capwc, st.depth + 1, sizeof *w->wc);
        w->wc[st.depth] = st.cell;
        if (st.depth < 2) continue;
        /* the membrane: the cells of the passages that end as hers does and began with a symbol of the oldest one's class */
        size_t base = w->wc[st.depth - 1], ns = siblings(L, L->past[st.depth - 1], w);
        for (size_t q = 0; q < ns; q++) {
            size_t t = w->sib[q], d = base;
            for (size_t b = 0; b < L->wlen[t] && d != NONE; b++) d = L->cell[d].child[L->word[t][b]];
            if (d == NONE || !L->cell[d].n) continue;
            w->mcell = grow(w->mcell, &w->capmcell, w->nmcell + 1, sizeof *w->mcell);
            w->mcell[w->nmcell++] = d, w->mnum[i]++, w->mtot[i] += L->cell[d].n;
        }
        if (w->mtot[i]) {
            size_t h = *perm(L, st.depth, false) + 1, b = *perm(L, st.depth, true) + 1;
            w->mwt[i] = (size_t)((wide)h * M / (h + b));
        }
        if (!w->mwt[i]) w->mnum[i] = 0;
    }
    if (!P) return;
    memset(P, 0, A * sizeof *P);
    w->mix = grow(w->mix, &w->capmix, A, sizeof *w->mix);
    size_t R = M;
    for (size_t i = S; i-- > 0;) {
        Cell *c = &L->cell[w->steps[i].cell];
        if (w->speak[i] && c->n) {
            size_t r, keep = muldiv(R, c->n, c->n + c->nt, &r);
            share_tallies(P, c->t, c->nt, c->n, keep, w);
            R -= keep;
        }
        if (w->mnum[i]) {
            size_t part = (size_t)((wide)R * w->mwt[i] / ((wide)M + w->mwt[i])), nt = 0;
            for (size_t k = 0; k < w->mnum[i]; k++) {         /* the neighbours' tallies, merged */
                const Cell *d = &L->cell[w->mcell[w->mfirst[i] + k]];
                for (size_t e = 0; e < d->nt; e++) {
                    size_t s = d->t[e].sym;
                    if (!w->mix[s]) {
                        w->touched = grow(w->touched, &w->captouched, nt + 1, sizeof *w->touched);
                        w->touched[nt++] = s;
                    }
                    w->mix[s] += d->t[e].count;
                }
            }
            w->rem = grow(w->rem, &w->caprem, nt + 1, sizeof *w->rem);
            size_t sum = 0;
            for (size_t e = 0; e < nt; e++) {
                size_t s = w->touched[e];
                wide q = (wide)part * w->mix[s];
                P[s] += (size_t)(q / w->mtot[i]), sum += (size_t)(q / w->mtot[i]);
                w->rem[e] = (Rem){(size_t)(q % w->mtot[i]), s};
                w->mix[s] = 0;
            }
            give_left(P, w->rem, nt, part - sum);
            R -= part;
        }
    }
    if (L->places && A) {
        if (w->lent) {
            w->rem = grow(w->rem, &w->caprem, A + 1, sizeof *w->rem);
            size_t *g = w->mix;
            for (size_t s = 0; s < A; s++) g[s] = (size_t)ground_of(L, w, s);
            share_dense(P, g, A, ground_sum(L, w), R, w);
            memset(g, 0, A * sizeof *g);
        } else {
            for (size_t s = 0; s < A; s++) P[s] += R / A;
            for (size_t s = 0; s < R % A; s++) P[s]++;
        }
    }
}

/* Sleep: when her body is full she lets go of the cells visited least, until half of it is free. A cell is visited no more
 * often than the cell above it, so what goes is always whole subtrees; what a cell held is still held, summed, above it. */
static void let_go(Level *L) {
    size_t N = L->ncell, *count = calloc(N + 1, sizeof *count), k = 0, low = 0;
    for (size_t c = 1; c < N; c++) count[L->cell[c].n < N ? L->cell[c].n : N]++;
    while (k < N && low + count[k] < N / 2) low += count[k++];
    free(count);
    size_t *to = malloc(N * sizeof *to), kept = 0;
    for (size_t c = 0; c < N; c++)
        if (c == 0 || L->cell[c].n > k) to[c] = kept, L->cell[kept++] = L->cell[c];
        else to[c] = NONE, free(L->cell[c].t);
    for (size_t c = 0; c < kept; c++)
        for (size_t b = 0; b < 2; b++)
            if (L->cell[c].child[b] != NONE) L->cell[c].child[b] = to[L->cell[c].child[b]];
    free(to);
    L->ncell = kept, L->sleeps++;
}

/* the index of s among a cell's tallies, or nt */
static size_t tally_at(const Cell *c, size_t s) {
    size_t i = 0;
    while (i < c->nt && c->t[i].sym != s) i++;
    return i;
}

/* one more of s at tally i (from tally_at); a tally moves one place forward when it passes the one before it */
static void tally_one(Cell *c, size_t i, size_t s) {
    c->n++;
    if (i == c->nt) {
        c->t = grow(c->t, &c->capt, c->nt + 1, sizeof *c->t);
        c->t[c->nt++] = (Tally){s, 1};
        return;
    }
    c->t[i].count++;
    if (i && c->t[i].count > c->t[i - 1].count) {
        Tally z = c->t[i];
        c->t[i] = c->t[i - 1], c->t[i - 1] = z;
    }
}

/* her passage settled: the cells it reaches, and kept as deep as they reach along it and one symbol more */
static void settle(Level *L, Work *w) {
    w->nsteps = path(L, &w->steps, &w->capsteps), w->settled = true;
    size_t deep = 0;
    for (size_t i = 0; i < w->nsteps; i++)
        if (w->steps[i].whole) deep = w->steps[i].depth;
    if (L->npast > deep + 1) L->npast = deep + 1;
}

/* The return: what came is judged on every cell of her passage and taken in on each, in one walk of the cells her
 * expectation came down; the tree grows one whole face deeper where her passage goes past it. */
static void hear(Level *L, Work *w, size_t x, bool judged) {
    size_t A = w->A, M = w->M, S = w->nsteps;
    bool judge = judged && x < A;
    wide W = ground_sum(L, w), a = judge && W ? ground_of(L, w, x) * M / W : 0;
    for (size_t i = 0; i < S; i++) {
        Step st = w->steps[i];
        Cell *c = &L->cell[st.cell];
        size_t at = tally_at(c, x);
        if (judge) {
            size_t own = at < c->nt ? c->t[at].count : 0;
            wide ab = a;
            if (w->mnum[i]) {
                size_t memx = 0, tot = w->mtot[i], wt = w->mwt[i];
                for (size_t k = 0; k < w->mnum[i]; k++) memx += tally_of(&L->cell[w->mcell[w->mfirst[i] + k]], x);
                ab = (a * tot + (wide)memx * wt) * M / (((wide)M + wt) * tot);
                if ((wide)memx * c->n > (wide)own * tot) (*perm(L, st.depth, false))++;    /* it helped */
                else (*perm(L, st.depth, true))++;
            }
            wide mine = c->n ? ((wide)own * M + (wide)c->nt * ab) / (c->n + c->nt) : ab;
            if (mine > ab) c->better++;
            else if (mine < ab) c->worse++;
            a = w->speak[i] ? mine : ab;
        }
        tally_one(c, at, x);
    }
    /* one whole face deeper where her passage goes past the tree */
    if (S) {
        Step last = w->steps[S - 1];
        size_t j = last.whole ? last.depth : last.depth - 1, b0 = last.whole ? 0 : last.bit, c = last.cell;
        if (j < L->npast && L->wlen[L->past[j]]) {
            size_t s = L->past[j];
            for (size_t b = b0; b < L->wlen[s]; b++) {
                size_t d = cell_new(L);
                L->cell[c].child[L->word[s][b]] = d, c = d;
                tally_one(&L->cell[c], 0, x);
            }
            L->cell[c].whole = true;
        }
    }
    L->past = grow(L->past, &L->cappast, L->npast + 2, sizeof *L->past);
    memmove(L->past + 1, L->past, L->npast * sizeof *L->past);
    L->past[0] = x, L->npast++;
    L->heard++;
    if (L->places && L->heard >= 2 * L->placed) L->placed = L->heard, place(L);
    if (L->body && L->ncell >= L->body) let_go(L);
    settle(L, w);
}

/* her face's width summed over every depth: on each whole cell of her passage, how many different symbols followed */
static size_t width(const Level *L, const Work *w) {
    size_t sum = 0;
    for (size_t i = 0; i < w->nsteps; i++)
        if (w->steps[i].whole) sum += L->cell[w->steps[i].cell].nt;
    return sum;
}

/* ---- the two levels ---- */
typedef struct { size_t first, next, sym, unit; } Lex;   /* the units' own tree, by their letters */

typedef struct {
    Level low, high;
    Work wl, wh;
    size_t *of, nof, capof;                      /* the low level's symbols: letters */
    size_t *ix, capix;                           /* the symbols in the order of their letters */
    size_t *upool, nup, capup;                   /* units, as the low level's symbols */
    size_t *uat, *ulen, nu, capu, capul;
    Lex *lex;
    size_t nlex, caplex;
    size_t *unit, nunit, capunit;                /* the unit she is inside */
    size_t wd[3], nwd;
    Tally *cand;                                 /* units the level above has seen follow where it stands, still like hers */
    size_t ncand, capcand;
    bool fresh;
    size_t *lent, caplent, lentot;
} Machine;

static void level_free(Level *L) {
    for (size_t c = 0; c < L->ncell; c++) free(L->cell[c].t);
    for (size_t x = 0; x < L->nsym; x++) free(L->word[x]);
    free(L->cell), free(L->word), free(L->wlen), free(L->fn), free(L->past), free(L->helped), free(L->hurt);
}

static void work_free(Work *w) {
    free(w->steps), free(w->speak), free(w->mfirst), free(w->mnum), free(w->mtot), free(w->mwt), free(w->mcell), free(w->wc);
    free(w->sib), free(w->fst), free(w->fnodes), free(w->mix), free(w->touched), free(w->rem);
}

static void machine_free(Machine *m) {
    level_free(&m->low), level_free(&m->high), work_free(&m->wl), work_free(&m->wh);
    free(m->of), free(m->ix), free(m->upool), free(m->uat), free(m->ulen), free(m->lex), free(m->unit), free(m->cand);
    free(m->lent);
}

static size_t lex_new(Machine *m, size_t sym) {
    m->lex = grow(m->lex, &m->caplex, m->nlex + 1, sizeof *m->lex);
    m->lex[m->nlex] = (Lex){NONE, NONE, sym, NONE};
    return m->nlex++;
}

static void machine_init(Machine *m) {
    memset(m, 0, sizeof *m);
    level_init(&m->low, true), level_init(&m->high, false);
    lex_new(m, NONE);
    m->fresh = true;
}

/* a letter's symbol, found among the letters in order; a letter first heard is born */
static size_t letter(Machine *m, size_t ch, bool make) {
    size_t lo = 0, hi = m->nof;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (m->of[m->ix[mid]] < ch) lo = mid + 1;
        else hi = mid;
    }
    if (lo < m->nof && m->of[m->ix[lo]] == ch) return m->ix[lo];
    if (!make) return NONE;
    m->of = grow(m->of, &m->capof, m->nof + 1, sizeof *m->of);
    m->ix = grow(m->ix, &m->capix, m->nof + 1, sizeof *m->ix);
    memmove(m->ix + lo + 1, m->ix + lo, (m->nof - lo) * sizeof *m->ix);
    m->ix[lo] = m->nof, m->of[m->nof++] = ch;
    born(&m->low);
    return m->nof - 1;
}

/* a unit's symbol above, found along its letters; a unit first heard is born */
static size_t unit_id(Machine *m, const size_t *u, size_t n) {
    size_t at = 0;
    for (size_t i = 0; i < n; i++) {
        size_t k = m->lex[at].first;
        while (k != NONE && m->lex[k].sym != u[i]) k = m->lex[k].next;
        if (k == NONE) {
            k = lex_new(m, u[i]);
            m->lex[k].next = m->lex[at].first, m->lex[at].first = k;
        }
        at = k;
    }
    if (m->lex[at].unit != NONE) return m->lex[at].unit;
    m->upool = grow(m->upool, &m->capup, m->nup + n, sizeof *m->upool);
    memcpy(m->upool + m->nup, u, n * sizeof *u);
    m->uat = grow(m->uat, &m->capu, m->nu + 1, sizeof *m->uat);
    m->ulen = grow(m->ulen, &m->capul, m->nu + 1, sizeof *m->ulen);
    m->uat[m->nu] = m->nup, m->ulen[m->nu] = n, m->nup += n;
    born(&m->high);
    m->lex[at].unit = m->nu;
    return m->nu++;
}

/* The level above lends what followed where it stands, as the next letter of the unit she is inside: the units its deepest
 * whole cell holds, kept while they still begin as her unit does. */
static void lend(Machine *m) {
    Level *H = &m->high;
    size_t A = m->low.nsym, k = m->nunit, keep = 0;
    if (m->fresh) {
        size_t deep = 0;
        if (!m->wh.settled) m->wh.nsteps = path(H, &m->wh.steps, &m->wh.capsteps), m->wh.settled = true;
        for (size_t i = 0; i < m->wh.nsteps; i++)
            if (m->wh.steps[i].whole) deep = m->wh.steps[i].cell;
        const Cell *c = &H->cell[deep];
        m->cand = grow(m->cand, &m->capcand, c->nt + 1, sizeof *m->cand);
        for (size_t i = 0; i < c->nt; i++) {
            size_t u = c->t[i].sym;
            if (m->ulen[u] > k && !memcmp(m->upool + m->uat[u], m->unit, k * sizeof *m->unit)) m->cand[keep++] = c->t[i];
        }
        m->fresh = false;
    } else
        for (size_t i = 0; i < m->ncand; i++) {
            size_t u = m->cand[i].sym;
            if (m->ulen[u] > k && m->upool[m->uat[u] + k - 1] == m->unit[k - 1]) m->cand[keep++] = m->cand[i];
        }
    m->ncand = keep;
    m->lent = grow(m->lent, &m->caplent, A + 1, sizeof *m->lent);
    memset(m->lent, 0, A * sizeof *m->lent);
    m->lentot = 0;
    for (size_t i = 0; i < keep; i++) {
        size_t x = m->upool[m->uat[m->cand[i].sym] + k];
        if (x < A) m->lent[x] += m->cand[i].count, m->lentot += m->cand[i].count;
    }
}

static void expect(Machine *m, size_t *P) { predict(&m->low, &m->wl, m->lent, m->lentot, P); }

static void listen_one(Machine *m, size_t ch, bool judged) {
    size_t x = letter(m, ch, true);
    if (x >= m->wl.A) judged = false;
    hear(&m->low, &m->wl, x, judged);
    m->unit = grow(m->unit, &m->capunit, m->nunit + 1, sizeof *m->unit);
    m->unit[m->nunit++] = x;
    size_t wv = width(&m->low, &m->wl);
    if (m->nwd == 3) m->wd[0] = m->wd[1], m->wd[1] = m->wd[2], m->wd[2] = wv;
    else m->wd[m->nwd++] = wv;
    if (m->nwd == 3 && m->wd[1] > m->wd[0] && m->wd[1] >= m->wd[2] && m->nunit > 1) {   /* her width peaked a moment ago */
        size_t u = unit_id(m, m->unit, m->nunit - 1);
        predict(&m->high, &m->wh, NULL, 0, NULL);
        hear(&m->high, &m->wh, u, true);
        m->unit[0] = m->unit[m->nunit - 1], m->nunit = 1, m->fresh = true;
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

static int books(const char *path, size_t want, size_t body) {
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
    m.low.body = m.high.body = body;
    size_t *P = NULL, capP = 0;
    size_t on = 0, all = 0, t0 = (size_t)time(NULL);
    for (size_t t = 0; t < n; t++) {
        P = grow(P, &capP, m.low.nsym + 1, sizeof *P);
        expect(&m, P);
        size_t x = letter(&m, lt[t], false);
        if (x != NONE && x < m.wl.A) on += P[x], all += m.wl.M;
        listen_one(&m, lt[t], true);
        if ((t + 1) % fifth == 0) {
            printf("to %zu: her share on what came %zu in a hundred; units above %zu; cells %zu; sleeps %zu; %zu s\n", t + 1,
                   all ? (size_t)((wide)on * 100 / all) : 0, m.nu, m.low.ncell, m.low.sleeps, (size_t)time(NULL) - t0);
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
        size_t *ls = malloc((m.ulen[u] + 1) * sizeof *ls);
        for (size_t i = 0; i < m.ulen[u]; i++) ls[i] = m.of[m.upool[m.uat[u] + i]];
        unsigned char *b = utf8(ls, m.ulen[u]);
        free(ls);
        printf(" [%s]", b), free(b);
    }
    printf("\n");
    machine_free(&m), free(P), free(text), free(lt), free(heard);
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "strings")) return strings();
    if ((argc == 4 || argc == 5) && !strcmp(argv[1], "books"))
        return books(argv[2], (size_t)strtoull(argv[3], NULL, 10), argc == 5 ? (size_t)strtoull(argv[4], NULL, 10) : 0);
    fprintf(stderr, "usage: machine strings | machine books PATH AMOUNT [CELLS]\n");
    return 2;
}
