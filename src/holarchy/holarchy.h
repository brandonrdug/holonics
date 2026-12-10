/* holarchy.h: levels of the medium, each hearing the units of the level below (docs/THE_LAW.md).
 *
 * A holon is a whole made of parts that is itself a part. Here a unit of one level is a run of that level's symbols, and it is one
 * symbol of the level above. Each level is a medium (src/simplex) that listens, writes and learns by the one step. A unit ends where
 * its level's certainty halves: the most the wave gives one port before a symbol is below half of what it gave before the last, so
 * at least one binary place of certainty was lost. Plain twin: Harris's segmentation by successor variety (1955), with the units then
 * heard by a context model of their own, as a word-level n-gram model hears words.
 *
 * Writing. The top level deals its next unit, one symbol a moment by carried remainders as a level deals its symbols, and each level
 * below spells it: follows its parts as if it heard them, without learning, so its context stays where the writing is. Level 1 holds
 * a class across a stretch of its units (src/hold): when it is the top, each port's drive is tilted by the class's share of its
 * symbol over the ground's, and at a stretch's end the same carried remainder picks the next class.
 */
#ifndef HOLARCHY_H
#define HOLARCHY_H

#include "hold/hold.h"
#include "simplex/simplex.h"

typedef struct {
    size_t parent, sym; /* the node it hangs from and the symbol of its level on the edge between */
    size_t kid_off, kid_len, kid_cap; /* its children in the order of their symbols, in the level's pool: found by halving */
    size_t unit;        /* the unit a run ending here is, or NONE */
} Spelling;

typedef struct {
    Simplex m;                        /* the level's medium */
    Spelling *node;                   /* the runs heard as units, a tree from node 0, the empty run */
    size_t n_nodes, node_cap;
    size_t *kid, n_kid, kid_cap;      /* the pool of each node's children in order */
    size_t *unit_node, n_units, unit_cap; /* each unit's last node */
    size_t at;                        /* where the unit being heard has reached */
    size_t held;                      /* the most the last wave gave one port */
    size_t cuts;                      /* units this level has closed */
} Level;

typedef struct {
    Level *lv;
    size_t n, cap;
    Hold hold;                         /* a class held across a stretch of the units level 1 hears (src/hold) */
    size_t stretched;                  /* the longest stretch level 1 holds of what it last heard (src/simplex), within the hold's */
    bool writing;                      /* writing since she last heard */
    size_t held, written, prompt_at;   /* the class held, the units written under it, where in what the hold heard the prompt began */
    size_t *tilt, n_tilt, tilt_cap, tilt_of; /* each port's tilt under the class tilt_of, to 2^-16, for the first n_tilt ports */
} Holarchy;

void holarchy_init(Holarchy *h, size_t levels);
void holarchy_free(Holarchy *h);

/* One symbol of the world at the bottom level; units closed there go up. */
void holarchy_hear(Holarchy *h, size_t sym);

/* A new prompt: every level's wave and run start again, and the hold's first class is the one the prompt's units score best. */
void holarchy_reset(Holarchy *h);

/* The unit being heard at each level, closed where the world has stopped, so writing starts on a boundary. */
void holarchy_close(Holarchy *h);

/* The top level deals a unit and the levels below spell it: writes its bottom symbols into out (room for cap) and returns how many. */
size_t holarchy_write(Holarchy *h, size_t *out, size_t cap);

/* A unit of level k as its symbols of level k, into out (room for cap); returns how many it wrote, or with out NULL its length. */
size_t holarchy_spell(const Holarchy *h, size_t k, size_t unit, size_t *out, size_t cap);

#endif
