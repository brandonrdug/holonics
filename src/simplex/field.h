/* field.h: unified 4-mode multi-fiber field over an immutable Simplex snapshot, plain C23 for cores and card.
 *
 * All fibers read the identical frozen snapshot (vx, ex, fx, tally, tube, ground Fenwick sums, shared immutable
 * remainder-stack root). Free navigation and proposal debit only lane-private sparse spend overlays (edge deltas,
 * vertex totals/tops, depth tally deltas) and pop down private cursors/spills over the shared root without touching
 * shared storage.
 * Direction, provenance, and write authority are strictly separated:
 *   - FIBER_OBSERVE  : world-clamped reception -> emits external commit delta
 *   - FIBER_NAVIGATE : free internal rollout   -> private spend overlay, zero persistent credit
 *   - FIBER_PROBE    : frozen-state evaluation -> clamped pricing, zero persistent credit
 *   - FIBER_PROPOSE  : free candidate emission -> records generation- and snapshot-stamped OPEN episode; requires
 *                      distinct PROV_EXTERNAL seal on the active snapshot to commit (peer echoes, self-seals,
 *                      stale snapshots, and recycled generations are denied; rejects close cleanly without
 *                      replaying the continuation as accepted hearing).
 * Peer messages travel through double-buffered target-generation-stamped mailboxes sorted canonically by
 * (target_id, sender_id, seq) and tagged PROV_PEER. Authorized external commits reduce in canonical
 * (opening_epoch, logical_id, episode_id, sub_seq) order, independent of physical lane order and seal arrival order.
 */
#ifndef SIMPLEX_FIELD_H
#define SIMPLEX_FIELD_H

#include "simplex/simplex.h"

typedef enum {
    FIBER_OBSERVE = 0,
    FIBER_NAVIGATE,
    FIBER_PROBE,
    FIBER_PROPOSE
} FiberMode;

typedef enum {
    PROV_EXTERNAL = 0,
    PROV_SELF,
    PROV_PEER
} FiberProvenance;

typedef enum {
    VERDICT_NONE = 0,
    VERDICT_ACCEPT,
    VERDICT_REJECT,
    VERDICT_EXPIRED
} FiberVerdict;

typedef enum {
    EP_OPEN = 0,
    EP_ACCEPTED,
    EP_REJECTED,
    EP_EXPIRED
} EpisodeState;

typedef enum {
    SEAL_OK_ACCEPTED = 0,
    SEAL_OK_REJECTED,
    SEAL_OK_EXPIRED,
    SEAL_DENY_AUTH,
    SEAL_DENY_STALE,
    SEAL_NOOP_DUP
} SealStatus;

typedef enum {
    PSET_OPEN = 0,
    PSET_CLOSED,
    PSET_EXPIRED
} ProposalSetState;

typedef struct {
    size_t set_id, snap_gen, commit_place, opening_epoch, winner_episode_id, authority_id;
    ProposalSetState state;
    bool drained;
} FieldProposalSet;

typedef struct { size_t v, total, top; } FiberSpendV;
typedef struct { size_t v, e, delta; } FiberSpendE;
typedef struct { size_t depth, once_add, once_sub, twice_add, twice_sub; } FiberSpendT;
typedef struct { size_t v, snap_gen, clock; } FiberOpening;

typedef struct {
    size_t sender_id, target_id, sender_gen, target_gen, seq, sym, payload;
    FiberProvenance provenance;
} FiberMail;

typedef struct {
    size_t origin_id, origin_gen, snap_gen, episode_id, seq_id, authority_id, proposal_set_id;
    size_t commit_place, opening_clock, opening_epoch, elapsed_ticks, pre_wave;
    EpisodeState state;
    FiberVerdict verdict;
    bool committed;
    size_t *syms, *pre_flow, *pre_arc, *pre_most, n_syms, cap;
} FiberEpisode;

typedef struct {
    size_t logical_id, generation, commit_place, local_clock, mail_seq;
    FiberMode mode;
    size_t clamped_sym, proposal_set_id;
    size_t *act, act_len, act_cap;
    size_t *prev, prev_len, prev_cap;
    size_t remainder, root_cursor;
    word *spill;
    size_t spill_len, spill_cap;
    size_t *ext_drive, ext_drive_len, ext_drive_cap;
    FiberSpendV *sv;
    size_t n_sv, sv_cap;
    FiberSpendE *se;
    size_t n_se, se_cap;
    FiberSpendT *st;
    size_t n_st, st_cap;
    FiberOpening *openings;
    size_t n_open, open_cap;
    size_t active_episode;
    FiberMail *inbox;
    size_t n_inbox, inbox_cap;
    size_t out_sym, out_port, out_said, out_flow, out_lo, out_arc, out_most;
    size_t accepted_count, rejected_count, expired_count;
} Fiber;

typedef struct {
    size_t logical_id, commit_place, step_seq, episode_id, sub_seq, sym, proposal_set_id, snap_gen;
} FieldCommit;

typedef void (*FieldCommitSink)(void *ctx, const FieldCommit *commit);

typedef struct {
    size_t wave, ground, n_ports, port_of_len, n_v, n_ex, n_fx;
    size_t tally_len, tube_len, tube_cells, root_len, deep_most, generation;
    size_t banded, band_first, ground_len, g_blk1_len, g_blk2_len, n_hubs, n_hub_edges;
    bool plain, resolved, ground_ordered;
    size_t *v_depth, *v_n, *v_edges, *v_edge_len, *v_faces, *v_face_len, *v_top, *v_last;
    size_t *e_port, *e_count, *f_child, *f_port;
    size_t *tally_once, *tally_twice;
    size_t *tube_carried, *tube_missed, *tube_row_off, *tube_row_len;
    size_t *port_sym, *port_v, *port_of, *ground_sums;
    size_t *g_pref, *g_ord_port, *g_ord_cnt, *g_blk_max1, *g_blk_max2, *g_blk_run;
    size_t *hub_v, *hub_off, *hub_pref, *hub_ord_port, *hub_ord_cnt;
    word *root_places;
    size_t d_v_depth, d_v_n, d_v_edges, d_v_edge_len, d_v_faces, d_v_face_len, d_v_top, d_v_last;
    size_t d_e_port, d_e_count, d_f_child, d_f_port;
    size_t d_tally_once, d_tally_twice;
    size_t d_tube_carried, d_tube_missed, d_tube_row_off, d_tube_row_len;
    size_t d_port_sym, d_port_v, d_port_of, d_ground_sums, d_root_places;
    size_t d_g_pref, d_g_ord_port, d_g_ord_cnt, d_g_blk_max1, d_g_blk_max2, d_g_blk_run;
    size_t d_hub_v, d_hub_off, d_hub_pref, d_hub_ord_port, d_hub_ord_cnt;
    bool on_card;
} FieldSnap;

/* Operands passed by value to field.card.c on both CPU stand-in and NVPTX card. */
typedef struct {
    size_t wave, ground, n_ports, port_of_len, n_v, tally_len, tube_len, root_len, deep_most;
    size_t plain, resolved, banded, band_first, ground_len, g_blk1_len, g_blk2_len, n_hubs, sparse;
    size_t n_lanes, steps;
    size_t act_stride, port_stride, sp_stride, spill_stride, se_stride, sv_stride, st_stride;
    size_t v_depth, v_n, v_edges, v_edge_len, v_faces, v_face_len, v_top, v_last;
    size_t e_port, e_count, f_child, f_port;
    size_t tally_once, tally_twice;
    size_t tube_carried, tube_missed, tube_row_off, tube_row_len;
    size_t port_sym, port_v, port_of, ground_sums, root_places;
    size_t g_pref, g_ord_port, g_ord_cnt, g_blk_max1, g_blk_max2, g_blk_run;
    size_t hub_v, hub_off, hub_pref, hub_ord_port, hub_ord_cnt;
    size_t mode, clamped_sym, rem, root_cursor, spill, spill_len;
    size_t act, act_len, prev, prev_len, chain, flow, drive, ord_f, ord_p, sp_port, sp_flow;
    size_t ext_drive, ext_drive_len;
    size_t se_v, se_e, se_d, n_se;
    size_t sv_v, sv_tot, sv_top, n_sv;
    size_t st_d, st_oa, st_os, st_ta, st_ts, n_st;
    size_t trace_sym, trace_port, trace_said, trace_flow, trace_lo, trace_arc, trace_most;
    size_t overflow;
} FieldOps;

typedef struct {
    Card *card;
    FieldSnap snap;
    Fiber *fibers;
    size_t n_fibers, fiber_cap;
    FiberEpisode *episodes;
    size_t n_episodes, ep_cap, next_episode_id;
    FieldProposalSet *proposal_sets;
    size_t n_proposal_sets, pset_cap, next_proposal_set_id;
    FiberMail *outbox;
    size_t n_outbox, outbox_cap, next_mail_seq;
    FieldCommit *pending;
    size_t n_pending, pend_cap, step_epoch;
    size_t accepted_episodes, rejected_episodes, expired_episodes;
    bool force_sparse;
    size_t d_cap_lanes, d_cap_steps, d_cap_act, d_cap_ports, d_cap_ord, d_cap_sp;
    size_t d_cap_spill, d_cap_se, d_cap_sv, d_cap_st;
    size_t d_mode, d_clamped_sym, d_rem, d_root_cursor, d_spill, d_spill_len;
    size_t d_act, d_act_len, d_prev, d_prev_len, d_chain, d_flow, d_drive, d_ord_f, d_ord_p, d_sp_port, d_sp_flow;
    size_t d_ext_drive, d_ext_drive_len;
    size_t d_se_v, d_se_e, d_se_d, d_n_se;
    size_t d_sv_v, d_sv_tot, d_sv_top, d_n_sv;
    size_t d_st_d, d_st_oa, d_st_os, d_st_ta, d_st_ts, d_n_st;
    size_t d_trace_sym, d_trace_port, d_trace_said, d_trace_flow, d_trace_lo, d_trace_arc, d_trace_most;
    size_t d_overflow;
    bool d_alloc;
} Field;

extern const CardLane field_lanes[];

void field_init(Field *f, Card *card);
void field_free(Field *f);
void field_snap_freeze(Field *f, const Simplex *s);
void field_attach_laid(Field *f, const Simplex *s); /* bind Field directly to GPU-resident Laid Simplex (zero graph copy) */
void field_set_sparse(Field *f, bool sparse);

size_t field_fiber_add(Field *f, const Simplex *s, size_t logical_id, size_t commit_place, FiberMode mode);
void field_fiber_recycle(Field *f, size_t idx, const Simplex *s, FiberMode mode);
void field_fiber_reverse_physical(Field *f);
size_t field_fiber_find(const Field *f, size_t logical_id);
void field_fiber_set_mode(Field *f, size_t idx, FiberMode mode, size_t clamped_sym);
void field_fiber_set_ext_drive(Field *f, size_t idx, const size_t *drive, size_t n);
void field_fiber_open_clock(Field *f, size_t idx, size_t v);
size_t field_fiber_elapsed(const Field *f, size_t idx, size_t v);

size_t field_proposal_set_begin(Field *f, size_t commit_place);
void field_fiber_set_proposal_set(Field *f, size_t idx, size_t set_id);
SealStatus field_proposal_set_close(Field *f, FiberProvenance prov, size_t authority_id,
                                    size_t set_id, size_t winner_episode_id);

void field_mail_send(Field *f, size_t sender_idx, size_t target_logical_id, size_t sym, size_t payload);
void field_mail_deliver(Field *f);

void field_step(Field *f);
void field_step_many(Field *f, size_t steps);
void field_step_laid(Field *f, Simplex *s); /* execute PROBE/NAVIGATE/PROPOSE/OBSERVE fibers directly against live Laid VRAM */
SealStatus field_seal(Field *f, FiberProvenance prov, size_t authority_id, size_t origin_id, size_t origin_gen,
                      size_t episode_id, size_t seq_id, FiberVerdict verdict);
size_t field_commit(Field *f, Simplex *s);
size_t field_commit_laid(Field *f, Simplex *s); /* commit sealed external updates directly onto live Laid VRAM */
size_t field_commit_with(Field *f, FieldCommitSink sink, void *ctx); /* canonical barrier-checked commit into arbitrary sink */

void field_save(const Field *f, void *file);
void field_load(Field *f, void *file);

#endif
