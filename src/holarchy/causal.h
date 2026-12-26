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
#include "simplex/simplex.h"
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
    CF_EXIT_SPACE,
    CF_EXIT_BREAK,
    CF_EXIT_OTHER,
    CF_EXIT_KINDS
};

enum {
    CF_BYTES        = 1 << (1 << (1 + 1 + 1)),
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
    CF_TAG_REPEAT   = (1 << 1 << 1) + 1 + 1 + 1,
    CF_TAG_SHARED   = 1 << (1 + 1 + 1),
    CF_TAG_SEPARATE = (1 << (1 + 1 + 1)) + 1,
    CF_TAG_OP_HEAD  = (1 << (1 + 1 + 1)) + 1 + 1,
    CF_TAG_CONT_FULL   = (1 << (1 + 1 + 1)) + 1 + 1 + 1,
    CF_TAG_CONT_PREV   = (1 << (1 + 1 + 1)) + (1 << (1 + 1)),
    CF_TAG_CONT_STRUCT = (1 << (1 + 1 + 1)) + (1 << (1 + 1)) + 1,
    CF_TAG_CONT_RECOND = (1 << (1 + 1 + 1)) + (1 << (1 + 1)) + 1 + 1,
    CF_TAG_CONT_BASE   = (1 << (1 + 1 + 1)) + (1 << (1 + 1)) + 1 + 1 + 1,
    CF_TAG_CONT_RECENT = 1 << (1 + 1 + 1 + 1),
    CF_TAG_CONT_PREVOP = (1 << (1 + 1 + 1 + 1)) + 1,
    CF_TAG_CONT_OOP    = (1 << (1 + 1 + 1 + 1)) + (1 << 1),
    CF_TAG_CONT_OOP_ANY = (1 << (1 + 1 + 1 + 1)) + (1 << 1) + 1,
    CF_TAG_COSET_OP    = (1 << (1 + 1 + 1 + 1)) + (1 << (1 + 1)),
    CF_TAG_CONT_COSET  = (1 << (1 + 1 + 1 + 1)) + (1 << (1 + 1)) + 1,
    CF_MAX_CONT_AGE    = (1 << (1 + 1 + 1)) - 1,
    CF_CONT_EXIT_MAX   = 1 << (1 + 1),
    CF_CONT_OPS        = 1 << (1 + 1 + 1),
    CF_CONT_SLOTS      = 1 << (1 + 1 + 1),
    CF_CONT_SIDES      = CF_CONT_SLOTS << 1,
    CF_CONT_AMBIG      = 1 << (1 + 1),
    CF_CONT_KEY_MAX    = 1 << (1 + 1 + 1 + 1 + 1),
    CF_MARK_MISS_RAW   = 1,
    CF_MARK_MISS_STRIP = 1 << 1,
    CF_MARK_HIT        = 1 << (1 + 1),
    CF_CUBE_CELLS      = 1 << (1 + 1 + 1),
    CF_HUB_OFFSET      = 1 << (1 << 1 << 1)
};

enum {
    CF_CONT_IDLE = 0,
    CF_CONT_ACTOR,
    CF_CONT_OP,
    CF_CONT_DEST
};

enum {
    CF_CONT_MODE_JOINT = 0,
    CF_CONT_MODE_OFF,
    CF_CONT_MODE_ACTOR,
    CF_CONT_MODE_NO_ORIGIN
};

enum {
    CF_CONT_RES_NO_MATCH = 0,
    CF_CONT_RES_OUTSIDE,
    CF_CONT_RES_TIED,
    CF_CONT_RES_UNCERTAIN,
    CF_CONT_RES_ADMITTED
};

typedef struct {
    size_t deficit[CF_GRID_M + 1];
    size_t episodes, censored;
    size_t theta_cache;
    bool theta_valid;
} CausalGate;

typedef struct {
    size_t sym[1 + 1]; /* rest symbol + 1 (0 = unused), ordered by count/weight */
    size_t cnt[1 + 1];
} CausalRest;

typedef struct {
    size_t counts[1 + 1][CF_DELAY_BINS][CF_OUTCOMES];
    size_t end_counts[1 + 1][CF_END_KINDS];
    size_t exit_counts[1 + 1][CF_EXIT_KINDS];
    CausalRest end_rest[1 + 1];
} CausalLaw;

/* Common-exposure frontier law (ContinuationEvidence.lean: L(H), U(H), complement, projection).
 * Exact conservation on every row:
 *   sum_s lower_slot[s] + sum_r ambig_cnt[r] + ambig_other + outside == obs. */
typedef struct {
    size_t birth_epoch, last_epoch;
    size_t obs, outside, ambig_other;
    size_t lower_slot[CF_CONT_SIDES];
    size_t ambig_mask[CF_CONT_AMBIG];
    size_t ambig_cnt[CF_CONT_AMBIG];
} CausalContFront;

/* Conditional action law P(actor_end, op, op_end, dest, dest_end, dest_exit | resolved slot).
 * Exact conservation on every row: sum_k op_cnt[k] + op_other == hit. */
typedef struct {
    size_t hit, op_other;
    size_t actor_end[CF_END_KINDS];
    size_t op_id[CF_CONT_OPS];
    size_t op_cnt[CF_CONT_OPS];
    size_t op_conj[CF_CONT_OPS];
    size_t op_same[CF_CONT_OPS];
    size_t op_end[CF_CONT_OPS][CF_END_KINDS];
    size_t dest_end[CF_CONT_OPS][CF_END_KINDS];
    size_t dest_exit[CF_CONT_OPS][CF_EXIT_KINDS];
    CausalRest actor_rest;
    CausalRest op_rest[CF_CONT_OPS];
    CausalRest dest_rest[CF_CONT_OPS];
} CausalContAction;

/* Auditable trace of the latest continuation proposal (separate gate, actor, op, dest pressure). */
typedef struct {
    size_t outcome, tier, front_obs, act_hit, op_cnt, dest_cnt;
    size_t gate_theta, actor_conf, op_conf, dest_conf;
} CausalContTrace;

typedef struct {
    size_t open_id, role_a, role_b, age_bin, span_len, open_op, open_coset;
} ContSnapCand;

typedef struct {
    bool live, discharged, is_unary, from_return;
    size_t fine_seq[CF_MAX_OPENER + 1 + 1];
    size_t seq_len, span_len;
    size_t role_a, role_b;
    size_t open_clause, open_id, clause_id, open_coset;
} CausalFace;

typedef struct {
    size_t reg_id, op_id, unit_id;
    bool is_carrier, is_op, is_glue;
} CausalTok;

enum {
    CF_CONT_FKEYS = 1 + 1 + 1 + 1 + 1 + 1,
    CF_CONT_AKEYS = 1 << (1 + 1 + 1),
    CF_BL_OF = 0, CF_BL_OH, CF_BL_OC, CF_BL_ANY, CF_BL_GOF, CF_BL_GOH, CF_BL_GOC, CF_BL_GANY, CF_BL_STRIDE
};

typedef struct {
    size_t of_sig, oh_sig, oc_sig, base_sig, ctag, qf_sig, emp_sig;
    size_t lid_q, lid_q_b, lid_e, lid_e_b, bin_off, dt, dbin;
    bool is_unary, valid;
} CausalPreFace;

typedef struct {
    bool active, elig, need_censor, need_quote, pre_snapped, is_sep;
    bool cont_op_done, cont_actor_done, inc_cont_completed;
    bool has_word, at_boundary, use_proj, lit_confirmed;
    bool pre_car, pre_op, pre_glue, has_obs, has_score, pre_voted, has_fids, has_aids;
    bool has_quote, quote_voted;
    size_t pre_epoch, pre_gen, pre_gate_eps, pre_bnd_gen;
    size_t end_kind, skip, lead_end, lit_reg, ew_reg, pre_reg, score_pre_reg, pre_p_rel, pre_p_pre, sid_pre, sid2_pre;
    size_t ew_lex_id, ew_op_id;
    size_t snap_lex_n, snap_ops_n, snap_frames_n, snap_laws_n, snap_fidx_n, snap_aidx_n;
    size_t fids[CF_CONT_FKEYS], aids[CF_CONT_AKEYS];
    size_t quote_fid, quote_tier_idx, quote_n_act;
    size_t quote_act_reg[CF_CONT_SIDES], quote_act_rel[CF_CONT_SIDES], quote_act_pre[CF_CONT_SIDES];
    size_t quote_out_rel, quote_out_pre, quote_unc_rel, quote_unc_pre;
    size_t nr, r_cap, *rpos, *af_sig, *ag_sig;
    bool *ag_chg;
    size_t n_faces, faces_cap;
    CausalPreFace *faces;
    size_t n_bin_lids, bin_lids_cap, *bin_lids;
} CausalPre;

typedef struct {
    void *wit, *scores, *end_s, *exit_s, *mnum, *lr_ord, *lr_tmp;
    size_t *rel_v, *pre_v, *mix_v;
    size_t wit_cap, scores_cap, end_cap, exit_cap, slots_cap, mnum_cap, lr_cap;
} CausalScoreBuf;

typedef struct {
    CausalFace *open;
    size_t n_open, open_cap, clause_tick, next_open_id;
    CausalTok *clause;
    size_t n_clause, clause_cap;
    unsigned char *rbytes, *rmid;
    size_t rbytes_n, rbytes_cap;
    size_t *roff, *rlen, n_regs, regs_cap;
    unsigned char word[CF_MAX_WORD];
    size_t word_len, open_brk, prev_rest_sym;
    bool apart, prev_rest, word_after_rest, exit_armed;
    size_t active_reg, active_pos, remaining;
    size_t active_end[CF_END_KINDS];
    size_t active_exit[CF_EXIT_KINDS];
    CausalRest active_rest;
    size_t exit_law[CF_MAX_OPEN];
    size_t exit_side[CF_MAX_OPEN];
    size_t n_exit_pend;
    size_t prev_clause_op;
    bool prev_clause_returned, cur_clause_returned;
    size_t dis_a[CF_MAX_OPEN], dis_b[CF_MAX_OPEN], n_dis;
    /* Frozen pre-clause frontier & actor quote for common-exposure learning & conditioning. */
    bool snap_valid, snap_post_ret, snap_quoted, snap_voted, cont_tried;
    size_t snap_prev_op, snap_n_cand, snap_epoch, snap_gen, snap_bnd_sym;
    ContSnapCand snap_cand[CF_MAX_OPEN];
    size_t snap_n_act;
    size_t snap_act_reg[CF_CONT_SIDES];
    size_t snap_act_rel[CF_CONT_SIDES];
    size_t snap_act_pre[CF_CONT_SIDES];
    size_t snap_out_rel, snap_out_pre;
    size_t snap_unc_rel, snap_unc_pre;
    size_t snap_actor_reg, snap_actor_end, snap_actor_sym;
    size_t snap_op_id, snap_op_end, snap_op_sym;
    size_t snap_dest_reg, snap_dest_end, snap_dest_sym;
    /* Active phased joint continuation hypothesis with separated conditional pressure
     * and runtime-only precision-weighted multi-operator vocation flock (GenerativeFlock.lean). */
    size_t cont_phase, cont_origin, cont_actor, cont_op, cont_dest, cont_pos;
    size_t cont_actor_conf, cont_op_conf, cont_dest_conf, cont_rem;
    size_t cont_actor_end[CF_END_KINDS];
    size_t cont_op_end[CF_END_KINDS];
    size_t cont_end[CF_END_KINDS];
    size_t cont_exit[CF_EXIT_KINDS];
    CausalRest cont_actor_rest, cont_op_rest, cont_rest;
    size_t cont_n_ops, cont_op_other_w, cont_last_wave;
    size_t cont_ops[CF_CONT_OPS];
    size_t cont_op_w[CF_CONT_OPS];
    size_t cont_op_flow[CF_CONT_OPS];
    size_t cont_op_dest[CF_CONT_OPS];
    size_t cont_op_dconf[CF_CONT_OPS];
    size_t cont_op_ends[CF_CONT_OPS][CF_END_KINDS];
    size_t cont_dest_ends[CF_CONT_OPS][CF_END_KINDS];
    size_t cont_dest_exits[CF_CONT_OPS][CF_EXIT_KINDS];
    CausalRest cont_op_rests[CF_CONT_OPS];
    CausalRest cont_dest_rests[CF_CONT_OPS];
    size_t cont_exit_act[CF_CONT_EXIT_MAX];
    size_t cont_exit_gen[CF_CONT_EXIT_MAX];
    size_t cont_exit_slot[CF_CONT_EXIT_MAX];
    size_t n_cont_exit;
    CausalPre pre;
} CausalPlace;

typedef struct CausalFaces {
    struct Holarchy *h;
    struct Registers *reg;
    Runs lex, op_trie, frames, law_idx, cont_fidx, cont_aidx;
    size_t *lex_n, n_lex, lex_cap, total_words;
    unsigned char *lex_mark, *lex_miss_sym;
    unsigned char *op_bytes;
    size_t op_bytes_n, op_bytes_cap;
    size_t *op_off, *op_len, op_cap;
    size_t n_ops, n_frames, any_bin_sig;
    CausalLaw *laws;
    size_t n_laws, laws_cap, max_laws, max_vocab;
    CausalContFront *cont_fronts;
    size_t n_cont_fronts, cont_fronts_cap;
    CausalContAction *cont_acts;
    size_t n_cont_acts, cont_acts_cap;
    size_t cont_epoch, cont_gen;
    size_t lead_hit[CF_BYTES], lead_miss[CF_BYTES];
    size_t lead_var[CF_BYTES], mid_seen[CF_BYTES];
    size_t surv_opened;
    size_t surv_returned[CF_DELAY_BINS];
    size_t surv_displaced[CF_DELAY_BINS];
    size_t surv_censored[CF_DELAY_BINS];
    size_t surv_superseded[CF_DELAY_BINS];
    size_t bytes_seen, bytes_eligible, words_seen, words_eligible;
    size_t cont_learn_hit, cont_learn_ambig, cont_learn_outside;
    size_t coset_op_gen, coset_op_cap;
    bool *coset_op_cls; /* cached O(1) per-coset operator-class bit, invalidated on cosets.generation */
    size_t cont_attempts, cont_opps, cont_retries;
    size_t cont_admitted, cont_reconditioned, cont_completed;
    size_t cont_declined, cont_no_match, cont_tied, cont_outside, cont_uncertain;
    size_t cont_mode;
    CausalContTrace last_trace;
    CausalGate gate, cont_gate;
    CausalPlace *places;
    size_t n_places, places_cap, here;
    bool enabled, snap_apart;
    size_t bnd_gen, moment_gen, snap_lex_n, snap_ops_n, snap_frames_n, snap_laws_n, snap_fidx_n, snap_aidx_n;
    size_t *law_stamp, law_stamp_cap;
    size_t *front_stamp, front_stamp_cap;
    size_t *exp2_tab;
    size_t n_shards, **act_idx, *act_n, *act_cap, *shard_elig;
    bool act_ready;
    BitField frame_born, law_born, front_born, act_born;
    CausalScoreBuf scbuf;
} CausalFaces;

void causal_snap(CausalFaces *cf);
void causal_hear_at_core(CausalFaces *cf, size_t n, const size_t *place, const size_t *sym, size_t from, size_t to, size_t core);

void causal_init(CausalFaces *cf, struct Holarchy *h, struct Registers *reg);
void causal_free(CausalFaces *cf);
void causal_reset(CausalFaces *cf);
void causal_partition(CausalFaces *cf, bool learn);
void causal_retire_place(CausalFaces *cf, size_t p, bool learn);
void causal_compact(CausalFaces *cf);
void causal_io(Io *io, CausalFaces *cf);

size_t causal_gate_theta(const CausalGate *g);
void causal_gate_observe(CausalGate *g, size_t p_num, size_t q_num, size_t scale, bool censored);
bool causal_is_boundary_prefix(const CausalFaces *cf, size_t sym);

/* Direct single-byte feed, passage query, and exact pre-arrival distribution (for checks and standalone use). */
void causal_feed(CausalFaces *cf, size_t sym, bool learn);
size_t causal_query_here(const CausalFaces *cf, size_t *confidence, const unsigned char **spell, size_t *len);
bool causal_dist_here(const CausalFaces *cf, size_t *best_reg, size_t *conf,
                      size_t *p_rel, size_t *q_pre, size_t *mix, size_t cap);

/* Exact 2x2x2 three-way binary contrast cube (ReceiverWitness.lean: one_missing_coordinate,
 * parity, pair_product). Pairwise margins fix 7 of 8 degrees of freedom; storing the single
 * joint corner n000 reconstructs all 8 joint cells exactly and separates even vs odd parity. */
typedef struct {
    size_t n;
    size_t m_xy[1 + 1][1 + 1];
    size_t m_xz[1 + 1][1 + 1];
    size_t m_yz[1 + 1][1 + 1];
    size_t n000;
} CausalCube;

void causal_cube_observe(CausalCube *c, bool x, bool y, bool z);
bool causal_cube_cells(const CausalCube *c, size_t cell[CF_CUBE_CELLS]);
void causal_cube_parity_range(const CausalCube *c, size_t *min_even, size_t *min_odd);
bool causal_cube_support_closed(const CausalCube *c);
bool causal_cube_factorizable(const CausalCube *c);
size_t causal_cube_predict_z(const CausalCube *c, bool x, bool y, size_t scale);

#endif
