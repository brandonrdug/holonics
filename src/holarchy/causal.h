/* causal.h: Level-2 Open Causal Faces organ (ReturnQuotient.lean, BoundedAdmission.lean,
 * DiscreteHodge.lean, QuotientIrreversibility.lean).
 * Grammar-free dual-role carrier/operator causal faces tracked across multiple places,
 * with lazy return-only law birth, two-tier ReturnQuotient backoff (exact pair ->
 * query-head structural), immediate reunion discharge, word-boundary termination,
 * and an O(M) constant-space fixed-point log-deficit AdmissionGate. */
#ifndef HOLARCHY_CAUSAL_H
#define HOLARCHY_CAUSAL_H

#include "hold/hold.h"
#include "holarchy/runs.h"
#include <stdbool.h>
#include <stddef.h>

struct Holarchy;
struct Registers;

enum {
    CF_OUT_CONJ,
    CF_OUT_SAME,
    CF_OUT_OTHER,
    CF_OUTCOMES
};

enum {
    CF_END_REST,
    CF_END_SPACE,
    CF_END_MARK,
    CF_END_KINDS
};

enum {
    CF_DELAY_BINS   = (1 << 1 << 1) + 1,
    CF_GRID_M       = 1 << (1 << 1 << 1),
    CF_MAX_OPEN     = (1 << (1 << 1 << 1)) + (1 << (1 + 1 + 1)),
    CF_MAX_OPENER   = 1 << 1 << 1,
    CF_MAX_QUERY    = 1 + 1 + 1,
    CF_MAX_WORD     = 1 << (1 + 1 + 1 + 1 + 1 + 1),
    CF_MIN_OBS      = 1 << 1 << 1,
    CF_SLOT_GAP     = 1,
    CF_TAG_BIN_F    = 1,
    CF_TAG_BIN_ANY  = 1 + 1,
    CF_TAG_PAR_F    = 1 + 1 + 1,
    CF_TAG_AFT_F    = 1 << 1 << 1,
    CF_TAG_EMP_F    = (1 << 1 << 1) + 1,
    CF_TAG_HEAD     = (1 << 1 << 1) + 1 + 1,
    CF_HUB_OFFSET   = 1 << (1 << 1 << 1)
};

typedef struct {
    size_t deficit[CF_GRID_M + 1];
    size_t episodes, censored;
} CausalGate;

typedef struct {
    size_t counts[1 + 1][CF_DELAY_BINS][CF_OUTCOMES];
    size_t end_counts[1 + 1][CF_END_KINDS];
} CausalLaw;

typedef struct {
    bool live, discharged, is_unary;
    size_t fine_seq[CF_MAX_OPENER + 1 + 1];
    size_t seq_len, span_len;
    size_t role_a, role_b;
    size_t open_clause;
} CausalFace;

typedef struct {
    size_t reg_id, op_id;
    bool is_carrier, is_op, is_glue;
} CausalTok;

typedef struct {
    CausalFace *open;
    size_t n_open, open_cap, clause_tick;
    CausalTok *clause;
    size_t n_clause, clause_cap;
    unsigned char *rbytes;
    size_t rbytes_n, rbytes_cap;
    size_t *roff, *rlen, n_regs, regs_cap;
    unsigned char word[CF_MAX_WORD];
    size_t word_len, open_brk;
    bool apart, prev_rest;
    size_t active_reg, active_pos, remaining;
    size_t active_end[CF_END_KINDS];
} CausalPlace;

typedef struct CausalFaces {
    struct Holarchy *h;
    struct Registers *reg;
    Runs lex, op_trie, frames, law_idx;
    size_t *lex_n, n_lex, lex_cap, total_words;
    size_t n_ops, n_frames, any_bin_sig;
    CausalLaw *laws;
    size_t n_laws, laws_cap, max_laws, max_vocab;
    CausalGate gate;
    CausalPlace *places;
    size_t n_places, places_cap, here;
    bool enabled;
} CausalFaces;

void causal_init(CausalFaces *cf, struct Holarchy *h, struct Registers *reg);
void causal_free(CausalFaces *cf);
void causal_reset(CausalFaces *cf);
void causal_partition(CausalFaces *cf, bool learn);
void causal_compact(CausalFaces *cf);
void causal_io(Io *io, CausalFaces *cf);

size_t causal_gate_theta(const CausalGate *g);
void causal_gate_observe(CausalGate *g, size_t p_num, size_t q_num, size_t scale, bool censored);

/* Direct single-byte feed, passage query, and exact pre-arrival distribution (for checks and standalone use). */
void causal_feed(CausalFaces *cf, size_t sym, bool learn);
size_t causal_query_here(const CausalFaces *cf, size_t *confidence, const unsigned char **spell, size_t *len);
bool causal_dist_here(const CausalFaces *cf, size_t *best_reg, size_t *conf,
                      size_t *p_rel, size_t *q_pre, size_t *mix, size_t cap);

#endif
