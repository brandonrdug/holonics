/* Ordered run trees shared by the levels, registers and exposure clocks. */
#ifndef HOLARCHY_RUNS_H
#define HOLARCHY_RUNS_H

#include "number/number.h"
#include <stdckdint.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    size_t parent, sym; /* the node it hangs from and the symbol of its level on the edge between */
    size_t kid_off, kid_len, kid_cap; /* its children in the order of their symbols, in the tree's pool: found by halving */
    size_t n;           /* a level's: the unit a run ending here is, or NONE; a lending's: how many of its units begin with it */
} Spelling;

typedef struct {                      /* runs, a tree from node 0, the empty run */
    Spelling *node;
    size_t n_nodes, node_cap;
    size_t *kid, n_kid, kid_cap;      /* the pool of each node's children in order */
    size_t *symbols, symbol_cap;      /* derived labels of live children, at their offsets in kid */
    size_t *gone, n_gone, gone_cap;   /* the nodes let go (holarchy_compact), a parent of none each: taken again before new ones */
    size_t *root_kid, root_cap;       /* optional O(1) root index when flat_root is enabled (upper-level phrase trees) */
    bool flat_root;
} Runs;

static inline size_t new_node(Runs *R, size_t parent, size_t sym, size_t n) {
    size_t k;
    if (R->n_gone) k = R->gone[--R->n_gone]; /* a node let go, taken again */
    else R->node = room_for(R->node, &R->node_cap, R->n_nodes + 1, sizeof *R->node), k = R->n_nodes++;
    R->node[k] = (Spelling){.parent = parent, .sym = sym, .n = n};
    return k;
}

static inline void runs_init(Runs *R, size_t n) { memset(R, 0, sizeof *R), (void)new_node(R, NONE, NONE, n); }

static inline void runs_drop_column(Runs *R) { free(R->symbols), R->symbols = NULL, R->symbol_cap = 0; }

static inline void runs_free(Runs *R) { free(R->node), free(R->kid), free(R->gone), free(R->symbols), free(R->root_kid), memset(R, 0, sizeof *R); }

static inline void runs_rebuild_root(Runs *R) {
    free(R->root_kid), R->root_kid = NULL, R->root_cap = 0;
    if (!R->flat_root || !R->n_nodes) return;
    const Spelling *root = &R->node[0];
    size_t max_sym = 0;
    for (size_t i = 0; i < root->kid_len; i++) {
        size_t sym = R->node[R->kid[root->kid_off + i]].sym;
        if (sym + 1 > max_sym) max_sym = sym + 1;
    }
    if (!max_sym) return;
    R->root_cap = room_past(max_sym);
    R->root_kid = nought(R->root_cap, sizeof *R->root_kid);
    for (size_t i = 0; i < root->kid_len; i++) {
        size_t ch = R->kid[root->kid_off + i];
        R->root_kid[R->node[ch].sym] = ch;
    }
}

/* The register searches the same trees at every place. Read the
 * keys in pool order without an extra scattered node lookup at
 * every bisection. Keep only on trees grown by runs_child. Drop
 * before editing a list directly or reading a replacement tree. */
static inline void runs_column(Runs *R) {
    if (R->symbols || !R->n_kid) return;
    R->symbols = room_for(R->symbols,&R->symbol_cap,R->n_kid,sizeof *R->symbols);
    for (size_t j = 0; j < R->n_nodes; j++) {
        const Spelling *p = R->node+j;
        for (size_t c = p->kid_off; c < p->kid_off + p->kid_len; c++)
            R->symbols[c] = R->node[R->kid[c]].sym;
    }
}

static inline size_t runs_halve(const Runs *R, size_t at, size_t sym, size_t *lo) { /* the child of `at` by sym, or NONE and where it goes */
    size_t hi = R->node[at].kid_len;
    *lo = 0;
    while (*lo < hi) {
        size_t mid = *lo + ((hi - *lo) >> 1), at_mid = R->node[at].kid_off + mid;
        size_t key = R->symbols ? R->symbols[at_mid] : R->node[R->kid[at_mid]].sym;
        if (key == sym) return R->kid[at_mid];
        if (key < sym) *lo = mid + 1;
        else hi = mid;
    }
    return NONE;
}

static inline size_t runs_find(const Runs *R, size_t at, size_t sym) {
    if (R->flat_root && !at)
        return sym < R->root_cap && R->root_kid[sym] ? R->root_kid[sym] : NONE;
    size_t lo;
    return runs_halve(R, at, sym, &lo);
}

static inline size_t runs_child(Runs *R, size_t at, size_t sym, size_t n) { /* the node past `at` by sym, made (holding n) if new */
    size_t lo, k;
    if (R->flat_root && !at) {
        if (sym < R->root_cap && R->root_kid[sym]) return R->root_kid[sym];
        lo = R->node[0].kid_len;
    } else {
        k = runs_halve(R, at, sym, &lo);
        if (k != NONE) return k;
    }
    if (R->node[at].kid_len == R->node[at].kid_cap) {
        size_t ncap = room_past(R->node[at].kid_len + 1), noff = R->n_kid;
        if (ckd_add(&R->n_kid, R->n_kid, ncap)) refuse("a tree's runs");
        R->kid = nought_for(R->kid, &R->kid_cap, R->n_kid, sizeof *R->kid); /* a run's room not yet a child's holds nought: a state is
                                                                              * written whole and the same each time */
        if (R->node[at].kid_len) memcpy(R->kid + noff, R->kid + R->node[at].kid_off, R->node[at].kid_len * sizeof *R->kid);
        if (R->symbols) {
            R->symbols = room_for(R->symbols,&R->symbol_cap,R->n_kid,sizeof *R->symbols);
            if (R->node[at].kid_len) memcpy(R->symbols+noff,R->symbols+R->node[at].kid_off,R->node[at].kid_len*sizeof *R->symbols);
        }
        R->node[at].kid_off = noff, R->node[at].kid_cap = ncap;
    }
    k = new_node(R, at, sym, n);
    size_t *kid = R->kid + R->node[at].kid_off;
    if (!(R->flat_root && !at)) {
        memmove(kid + lo + 1, kid + lo, (R->node[at].kid_len - lo) * sizeof *kid);
        if (R->symbols) {
            size_t *keys = R->symbols + R->node[at].kid_off;
            memmove(keys+lo+1,keys+lo,(R->node[at].kid_len-lo)*sizeof *keys);
            keys[lo] = sym;
        }
    } else if (R->symbols) {
        R->symbols[R->node[0].kid_off + lo] = sym;
    }
    kid[lo] = k, R->node[at].kid_len++;
    if (R->flat_root && !at) {
        if (sym >= R->root_cap) {
            size_t old = R->root_cap, cap = room_past(sym + 1);
            R->root_kid = resized(R->root_kid, cap, sizeof *R->root_kid);
            memset(R->root_kid + old, 0, (cap - old) * sizeof *R->root_kid);
            R->root_cap = cap;
        }
        R->root_kid[sym] = k;
    }
    return k;
}
#endif
