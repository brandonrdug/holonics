/* field.c: host orchestration, target-generation canonical mailboxes, generation- & snapshot-stamped episodes,
 * external seal authority, arrival-order-independent commits, canonical persistence, and CPU/GPU launch
 * (including exact resolved durations and O(active) sparse higher-level support) for field.h. */
#include "simplex/field.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static size_t f_sum(size_t a, size_t b, const char *what) {
    size_t z;
    HELD_ADD(&z, a, b, what);
    return z;
}

static size_t f_prod(size_t a, size_t b, const char *what) {
    size_t z;
    if (ckd_mul(&z, a, b)) refuse(what);
    return z;
}

static size_t f_sz_bytes(size_t n) { return f_prod(n, sizeof(size_t), "field words"); }
static size_t f_w_bytes(size_t n) { return f_prod(n, sizeof(word), "field spill words"); }

static size_t card_up(Card *c, const void *src, size_t bytes) {
    size_t sz = bytes ? bytes : sizeof(size_t);
    size_t at = card_alloc(c, sz);
    if (bytes) card_put(c, at, src, bytes);
    return at;
}

static void snap_release_card(Field *f) {
    FieldSnap *sn = &f->snap;
    if (!f->card || !sn->on_card) return;
    size_t addrs[] = {
        sn->d_v_depth, sn->d_v_n, sn->d_v_edges, sn->d_v_edge_len, sn->d_v_faces, sn->d_v_face_len,
        sn->d_v_top, sn->d_v_last, sn->d_e_port, sn->d_e_count, sn->d_f_child, sn->d_f_port,
        sn->d_tally_once, sn->d_tally_twice, sn->d_tube_carried, sn->d_tube_missed,
        sn->d_tube_row_off, sn->d_tube_row_len, sn->d_port_sym, sn->d_port_v, sn->d_port_of,
        sn->d_ground_sums, sn->d_root_places,
        sn->d_g_pref, sn->d_g_ord_port, sn->d_g_ord_cnt, sn->d_g_blk_max1, sn->d_g_blk_max2, sn->d_g_blk_run,
        sn->d_hub_v, sn->d_hub_off, sn->d_hub_pref, sn->d_hub_ord_port, sn->d_hub_ord_cnt
    };
    for (size_t i = 0; i < sizeof addrs / sizeof *addrs; i++)
        if (addrs[i]) card_free(f->card, addrs[i]);
    sn->on_card = false;
}

static void snap_free_host(FieldSnap *sn) {
    free(sn->v_depth), free(sn->v_n), free(sn->v_edges), free(sn->v_edge_len);
    free(sn->v_faces), free(sn->v_face_len), free(sn->v_top), free(sn->v_last);
    free(sn->e_port), free(sn->e_count), free(sn->f_child), free(sn->f_port);
    free(sn->tally_once), free(sn->tally_twice);
    free(sn->tube_carried), free(sn->tube_missed), free(sn->tube_row_off), free(sn->tube_row_len);
    free(sn->port_sym), free(sn->port_v), free(sn->port_of), free(sn->ground_sums), free(sn->root_places);
    free(sn->g_pref), free(sn->g_ord_port), free(sn->g_ord_cnt);
    free(sn->g_blk_max1), free(sn->g_blk_max2), free(sn->g_blk_run);
    free(sn->hub_v), free(sn->hub_off), free(sn->hub_pref), free(sn->hub_ord_port), free(sn->hub_ord_cnt);
    sn->v_depth = sn->v_n = sn->v_edges = sn->v_edge_len = NULL;
    sn->v_faces = sn->v_face_len = sn->v_top = sn->v_last = NULL;
    sn->e_port = sn->e_count = sn->f_child = sn->f_port = NULL;
    sn->tally_once = sn->tally_twice = NULL;
    sn->tube_carried = sn->tube_missed = sn->tube_row_off = sn->tube_row_len = NULL;
    sn->port_sym = sn->port_v = sn->port_of = sn->ground_sums = NULL;
    sn->g_pref = sn->g_ord_port = sn->g_ord_cnt = sn->g_blk_max1 = sn->g_blk_max2 = sn->g_blk_run = NULL;
    sn->hub_v = sn->hub_off = sn->hub_pref = sn->hub_ord_port = sn->hub_ord_cnt = NULL;
    sn->root_places = NULL;
}

static void g_ord_sift(size_t *port, size_t *cnt, size_t root, size_t end) {
    for (;;) {
        size_t left = (root << 1) + 1;
        if (left >= end) break;
        size_t pick = root;
        size_t pc = cnt[pick], pp = port[pick];
        size_t lc = cnt[left], lp = port[left];
        if (lc < pc || (lc == pc && lp > pp)) pick = left, pc = lc, pp = lp;
        size_t right = left + 1;
        if (right < end) {
            size_t rc = cnt[right], rp = port[right];
            if (rc < pc || (rc == pc && rp > pp)) pick = right;
        }
        if (pick == root) break;
        size_t tc = cnt[root], tp = port[root];
        cnt[root] = cnt[pick], port[root] = port[pick];
        cnt[pick] = tc, port[pick] = tp;
        root = pick;
    }
}

/* Build descending-count ground port index, O(1) ground prefix sums, 2-level block-max skip tables,
 * and O(log E) prefix-sum + descending-count indices for all large non-ground hub vertices (edge_len >= 512). */
static void snap_build_ground_index(FieldSnap *sn) {
    size_t g_len = sn->ground_len;
    size_t b1_sh = 1 + 1 + 1 + 1 + 1 + 1;
    size_t b2_sh = b1_sh + b1_sh;
    size_t b1_sz = (size_t)1 << b1_sh;
    size_t b2_sz = (size_t)1 << b2_sh;
    sn->g_blk1_len = g_len ? (g_len + b1_sz - 1) >> b1_sh : 0;
    sn->g_blk2_len = g_len ? (g_len + b2_sz - 1) >> b2_sh : 0;
    sn->g_pref = nought(g_len ? g_len : 1, sizeof *sn->g_pref);
    sn->g_ord_port = nought(g_len ? g_len : 1, sizeof *sn->g_ord_port);
    sn->g_ord_cnt = nought(g_len ? g_len : 1, sizeof *sn->g_ord_cnt);
    sn->g_blk_max1 = nought(sn->g_blk1_len ? sn->g_blk1_len : 1, sizeof *sn->g_blk_max1);
    sn->g_blk_max2 = nought(sn->g_blk2_len ? sn->g_blk2_len : 1, sizeof *sn->g_blk_max2);
    sn->g_blk_run = nought(sn->g_blk1_len ? sn->g_blk1_len : 1, sizeof *sn->g_blk_run);
    if (g_len) {
        size_t goff = sn->v_edges[sn->ground];
        size_t run = 0;
        for (size_t p = 0; p < g_len; p++) {
            size_t b1 = p >> b1_sh, b2 = p >> b2_sh;
            if (!(p & (b1_sz - 1))) sn->g_blk_run[b1] = run;
            sn->g_pref[p] = run;
            size_t c = sn->e_count[goff + p];
            run = f_sum(run, c, "field ground run");
            if (c > sn->g_blk_max1[b1]) sn->g_blk_max1[b1] = c;
            if (c > sn->g_blk_max2[b2]) sn->g_blk_max2[b2] = c;
            sn->g_ord_port[p] = p;
            sn->g_ord_cnt[p] = c;
        }
        for (size_t i = g_len >> 1; i > 0; i--) g_ord_sift(sn->g_ord_port, sn->g_ord_cnt, i - 1, g_len);
        for (size_t end = g_len; end > 1; end--) {
            size_t tc = sn->g_ord_cnt[0], tp = sn->g_ord_port[0];
            sn->g_ord_cnt[0] = sn->g_ord_cnt[end - 1], sn->g_ord_port[0] = sn->g_ord_port[end - 1];
            sn->g_ord_cnt[end - 1] = tc, sn->g_ord_port[end - 1] = tp;
            g_ord_sift(sn->g_ord_port, sn->g_ord_cnt, 0, end - 1);
        }
    }
    size_t hub_min = (size_t)1 << (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1);
    size_t nh = 0, nhe = 0;
    for (size_t v = 0; v < sn->n_v; v++) {
        if (v == sn->ground || sn->v_edge_len[v] < hub_min) continue;
        nh++;
        nhe = f_sum(nhe, sn->v_edge_len[v], "field hub edges");
    }
    sn->n_hubs = nh;
    sn->n_hub_edges = nhe;
    sn->hub_v = nought(nh ? nh : 1, sizeof *sn->hub_v);
    sn->hub_off = nought(nh ? nh : 1, sizeof *sn->hub_off);
    sn->hub_pref = nought(nhe ? nhe : 1, sizeof *sn->hub_pref);
    sn->hub_ord_port = nought(nhe ? nhe : 1, sizeof *sn->hub_ord_port);
    sn->hub_ord_cnt = nought(nhe ? nhe : 1, sizeof *sn->hub_ord_cnt);
    size_t hi = 0, cur_off = 0;
    for (size_t v = 0; v < sn->n_v; v++) {
        if (v == sn->ground || sn->v_edge_len[v] < hub_min) continue;
        size_t len = sn->v_edge_len[v], eoff = sn->v_edges[v];
        sn->hub_v[hi] = v;
        sn->hub_off[hi] = cur_off;
        size_t *hp = sn->hub_pref + cur_off;
        size_t *op = sn->hub_ord_port + cur_off;
        size_t *oc = sn->hub_ord_cnt + cur_off;
        size_t run = 0;
        for (size_t i = 0; i < len; i++) {
            hp[i] = run;
            size_t c = sn->e_count[eoff + i];
            run = f_sum(run, c, "field hub run");
            op[i] = sn->e_port[eoff + i];
            oc[i] = c;
        }
        for (size_t i = len >> 1; i > 0; i--) g_ord_sift(op, oc, i - 1, len);
        for (size_t end = len; end > 1; end--) {
            size_t tc = oc[0], tp = op[0];
            oc[0] = oc[end - 1], op[0] = op[end - 1];
            oc[end - 1] = tc, op[end - 1] = tp;
            g_ord_sift(op, oc, 0, end - 1);
        }
        cur_off += len;
        hi++;
    }
}

static void snap_upload(Field *f) {
    FieldSnap *sn = &f->snap;
    if (!f->card) return;
    snap_release_card(f);
    Card *c = f->card;
    sn->d_v_depth = card_up(c, sn->v_depth, f_sz_bytes(sn->n_v));
    sn->d_v_n = card_up(c, sn->v_n, f_sz_bytes(sn->n_v));
    sn->d_v_edges = card_up(c, sn->v_edges, f_sz_bytes(sn->n_v));
    sn->d_v_edge_len = card_up(c, sn->v_edge_len, f_sz_bytes(sn->n_v));
    sn->d_v_faces = card_up(c, sn->v_faces, f_sz_bytes(sn->n_v));
    sn->d_v_face_len = card_up(c, sn->v_face_len, f_sz_bytes(sn->n_v));
    sn->d_v_top = card_up(c, sn->v_top, f_sz_bytes(sn->n_v));
    sn->d_v_last = card_up(c, sn->v_last, f_sz_bytes(sn->n_v));
    sn->d_e_port = card_up(c, sn->e_port, f_sz_bytes(sn->n_ex));
    sn->d_e_count = card_up(c, sn->e_count, f_sz_bytes(sn->n_ex));
    sn->d_f_child = card_up(c, sn->f_child, f_sz_bytes(sn->n_fx));
    sn->d_f_port = card_up(c, sn->f_port, f_sz_bytes(sn->n_fx));
    sn->d_tally_once = card_up(c, sn->tally_once, f_sz_bytes(sn->tally_len));
    sn->d_tally_twice = card_up(c, sn->tally_twice, f_sz_bytes(sn->tally_len));
    sn->d_tube_carried = card_up(c, sn->tube_carried, f_sz_bytes(sn->tube_cells));
    sn->d_tube_missed = card_up(c, sn->tube_missed, f_sz_bytes(sn->tube_cells));
    sn->d_tube_row_off = card_up(c, sn->tube_row_off, f_sz_bytes(sn->tube_len));
    sn->d_tube_row_len = card_up(c, sn->tube_row_len, f_sz_bytes(sn->tube_len));
    sn->d_port_sym = card_up(c, sn->port_sym, f_sz_bytes(sn->n_ports));
    sn->d_port_v = card_up(c, sn->port_v, f_sz_bytes(sn->n_ports));
    sn->d_port_of = card_up(c, sn->port_of, f_sz_bytes(sn->port_of_len));
    sn->d_ground_sums = card_up(c, sn->ground_sums, f_sz_bytes(sn->ground_len));
    sn->d_root_places = card_up(c, sn->root_places, f_w_bytes(sn->root_len));
    sn->d_g_pref = card_up(c, sn->g_pref, f_sz_bytes(sn->ground_len));
    sn->d_g_ord_port = card_up(c, sn->g_ord_port, f_sz_bytes(sn->ground_len));
    sn->d_g_ord_cnt = card_up(c, sn->g_ord_cnt, f_sz_bytes(sn->ground_len));
    sn->d_g_blk_max1 = card_up(c, sn->g_blk_max1, f_sz_bytes(sn->g_blk1_len));
    sn->d_g_blk_max2 = card_up(c, sn->g_blk_max2, f_sz_bytes(sn->g_blk2_len));
    sn->d_g_blk_run = card_up(c, sn->g_blk_run, f_sz_bytes(sn->g_blk1_len));
    sn->d_hub_v = card_up(c, sn->hub_v, f_sz_bytes(sn->n_hubs));
    sn->d_hub_off = card_up(c, sn->hub_off, f_sz_bytes(sn->n_hubs));
    sn->d_hub_pref = card_up(c, sn->hub_pref, f_sz_bytes(sn->n_hub_edges));
    sn->d_hub_ord_port = card_up(c, sn->hub_ord_port, f_sz_bytes(sn->n_hub_edges));
    sn->d_hub_ord_cnt = card_up(c, sn->hub_ord_cnt, f_sz_bytes(sn->n_hub_edges));
    sn->on_card = true;
}

static void batch_free_card(Field *f) {
    if (!f->card || !f->d_alloc) return;
    size_t addrs[] = {
        f->d_mode, f->d_clamped_sym, f->d_rem, f->d_root_cursor, f->d_spill, f->d_spill_len,
        f->d_act, f->d_act_len, f->d_prev, f->d_prev_len, f->d_chain, f->d_flow, f->d_drive,
        f->d_ord_f, f->d_ord_p, f->d_sp_port, f->d_sp_flow, f->d_ext_drive, f->d_ext_drive_len,
        f->d_se_v, f->d_se_e, f->d_se_d, f->d_n_se,
        f->d_sv_v, f->d_sv_tot, f->d_sv_top, f->d_n_sv,
        f->d_st_d, f->d_st_oa, f->d_st_os, f->d_st_ta, f->d_st_ts, f->d_n_st,
        f->d_trace_sym, f->d_trace_port, f->d_trace_said, f->d_trace_flow,
        f->d_trace_lo, f->d_trace_arc, f->d_trace_most, f->d_overflow
    };
    for (size_t i = 0; i < sizeof addrs / sizeof *addrs; i++)
        if (addrs[i]) card_free(f->card, addrs[i]);
    f->d_alloc = false;
    f->d_cap_lanes = f->d_cap_steps = f->d_cap_act = f->d_cap_ports = f->d_cap_ord = f->d_cap_sp = 0;
    f->d_cap_spill = f->d_cap_se = f->d_cap_sv = f->d_cap_st = 0;
}

static void batch_ensure_card(Field *f, size_t lanes, size_t steps, size_t act_s, size_t port_s,
                              size_t ord_s, size_t sp_s, size_t spill_s, size_t se_s, size_t sv_s, size_t st_s) {
    if (f->d_alloc && lanes <= f->d_cap_lanes && steps <= f->d_cap_steps && act_s <= f->d_cap_act &&
        port_s <= f->d_cap_ports && ord_s <= f->d_cap_ord && sp_s <= f->d_cap_sp &&
        spill_s <= f->d_cap_spill && se_s <= f->d_cap_se && sv_s <= f->d_cap_sv && st_s <= f->d_cap_st)
        return;
    batch_free_card(f);
    Card *c = f->card;
    f->d_cap_lanes = room_past(lanes ? lanes : 1);
    f->d_cap_steps = room_past(steps ? steps : 1);
    f->d_cap_act = room_past(act_s ? act_s : 1);
    f->d_cap_ports = room_past(port_s ? port_s : 1);
    f->d_cap_ord = room_past(ord_s ? ord_s : 1);
    f->d_cap_sp = room_past(sp_s ? sp_s : 1);
    f->d_cap_spill = room_past(spill_s ? spill_s : 1);
    f->d_cap_se = room_past(se_s ? se_s : 1);
    f->d_cap_sv = room_past(sv_s ? sv_s : 1);
    f->d_cap_st = room_past(st_s ? st_s : 1);
    size_t L = f->d_cap_lanes;
    size_t trace_n = f_prod(L, f->d_cap_steps, "field trace");
    f->d_mode = card_alloc(c, f_sz_bytes(L));
    f->d_clamped_sym = card_alloc(c, f_sz_bytes(L));
    f->d_rem = card_alloc(c, f_sz_bytes(L));
    f->d_root_cursor = card_alloc(c, f_sz_bytes(L));
    f->d_spill = card_alloc(c, f_w_bytes(f_prod(L, f->d_cap_spill, "field spill")));
    f->d_spill_len = card_alloc(c, f_sz_bytes(L));
    f->d_act = card_alloc(c, f_sz_bytes(f_prod(L, f->d_cap_act, "field act")));
    f->d_act_len = card_alloc(c, f_sz_bytes(L));
    f->d_prev = card_alloc(c, f_sz_bytes(f_prod(L, f->d_cap_act, "field prev")));
    f->d_prev_len = card_alloc(c, f_sz_bytes(L));
    f->d_chain = card_alloc(c, f_sz_bytes(f_prod(L, f->d_cap_act, "field chain")));
    f->d_flow = card_alloc(c, f_sz_bytes(f_prod(L, f->d_cap_ports, "field flow")));
    f->d_drive = card_alloc(c, f_sz_bytes(f_prod(L, f->d_cap_ports, "field drive")));
    f->d_ord_f = card_alloc(c, f_sz_bytes(f_prod(L, f->d_cap_ord, "field ord")));
    f->d_ord_p = card_alloc(c, f_sz_bytes(f_prod(L, f->d_cap_ord, "field ord")));
    f->d_sp_port = card_alloc(c, f_sz_bytes(f_prod(L, f->d_cap_sp, "field sp")));
    f->d_sp_flow = card_alloc(c, f_sz_bytes(f_prod(L, f->d_cap_sp, "field sp")));
    f->d_ext_drive = card_alloc(c, f_sz_bytes(f_prod(L, f->d_cap_ports, "field ext drive")));
    f->d_ext_drive_len = card_alloc(c, f_sz_bytes(L));
    f->d_se_v = card_alloc(c, f_sz_bytes(f_prod(L, f->d_cap_se, "field se")));
    f->d_se_e = card_alloc(c, f_sz_bytes(f_prod(L, f->d_cap_se, "field se")));
    f->d_se_d = card_alloc(c, f_sz_bytes(f_prod(L, f->d_cap_se, "field se")));
    f->d_n_se = card_alloc(c, f_sz_bytes(L));
    f->d_sv_v = card_alloc(c, f_sz_bytes(f_prod(L, f->d_cap_sv, "field sv")));
    f->d_sv_tot = card_alloc(c, f_sz_bytes(f_prod(L, f->d_cap_sv, "field sv")));
    f->d_sv_top = card_alloc(c, f_sz_bytes(f_prod(L, f->d_cap_sv, "field sv")));
    f->d_n_sv = card_alloc(c, f_sz_bytes(L));
    f->d_st_d = card_alloc(c, f_sz_bytes(f_prod(L, f->d_cap_st, "field st")));
    f->d_st_oa = card_alloc(c, f_sz_bytes(f_prod(L, f->d_cap_st, "field st")));
    f->d_st_os = card_alloc(c, f_sz_bytes(f_prod(L, f->d_cap_st, "field st")));
    f->d_st_ta = card_alloc(c, f_sz_bytes(f_prod(L, f->d_cap_st, "field st")));
    f->d_st_ts = card_alloc(c, f_sz_bytes(f_prod(L, f->d_cap_st, "field st")));
    f->d_n_st = card_alloc(c, f_sz_bytes(L));
    f->d_trace_sym = card_alloc(c, f_sz_bytes(trace_n));
    f->d_trace_port = card_alloc(c, f_sz_bytes(trace_n));
    f->d_trace_said = card_alloc(c, f_sz_bytes(trace_n));
    f->d_trace_flow = card_alloc(c, f_sz_bytes(trace_n));
    f->d_trace_lo = card_alloc(c, f_sz_bytes(trace_n));
    f->d_trace_arc = card_alloc(c, f_sz_bytes(trace_n));
    f->d_trace_most = card_alloc(c, f_sz_bytes(trace_n));
    f->d_overflow = card_alloc(c, f_sz_bytes(L));
    f->d_alloc = true;
}

void field_init(Field *f, Card *card) {
    memset(f, 0, sizeof *f);
    f->card = card;
    f->next_episode_id = 1;
    f->next_proposal_set_id = 1;
    f->next_mail_seq = 1;
    if (card) card_load(card, "field", field_lanes);
}

void field_set_sparse(Field *f, bool sparse) { f->force_sparse = sparse; }

static void fiber_release(Fiber *fb) {
    free(fb->act), free(fb->prev), free(fb->spill), free(fb->ext_drive);
    free(fb->sv), free(fb->se), free(fb->st);
    free(fb->openings), free(fb->inbox);
    memset(fb, 0, sizeof *fb);
}

static void episode_release(FiberEpisode *ep) {
    free(ep->syms), free(ep->pre_flow), free(ep->pre_arc), free(ep->pre_most);
    memset(ep, 0, sizeof *ep);
}

void field_free(Field *f) {
    batch_free_card(f);
    snap_release_card(f);
    snap_free_host(&f->snap);
    for (size_t i = 0; i < f->n_fibers; i++) fiber_release(&f->fibers[i]);
    free(f->fibers);
    for (size_t i = 0; i < f->n_episodes; i++) episode_release(&f->episodes[i]);
    free(f->episodes);
    free(f->proposal_sets), free(f->outbox), free(f->pending);
    memset(f, 0, sizeof *f);
}

static void fiber_clone_wave(Fiber *fb, const Field *f, const Simplex *s) {
    fb->act_len = s->act_len;
    fb->act = room_for(fb->act, &fb->act_cap, fb->act_len ? fb->act_len : 1, sizeof *fb->act);
    if (fb->act_len) memcpy(fb->act, s->act_list, f_sz_bytes(fb->act_len));
    fb->prev_len = s->prev_len;
    fb->prev = room_for(fb->prev, &fb->prev_cap, fb->prev_len ? fb->prev_len : 1, sizeof *fb->prev);
    if (fb->prev_len) memcpy(fb->prev, s->prev_list, f_sz_bytes(fb->prev_len));
    fb->remainder = s->remainder;
    if (s->n_places > f->snap.root_len) {
        fb->root_cursor = f->snap.root_len;
        fb->spill_len = s->n_places - f->snap.root_len;
        fb->spill = room_for(fb->spill, &fb->spill_cap, fb->spill_len, sizeof *fb->spill);
        memcpy(fb->spill, s->places + f->snap.root_len, f_w_bytes(fb->spill_len));
    } else {
        fb->root_cursor = s->n_places;
        fb->spill_len = 0;
    }
    fb->ext_drive_len = 0;
    fb->n_sv = fb->n_se = fb->n_st = fb->n_open = 0;
    fb->n_inbox = 0;
    fb->out_sym = fb->out_port = fb->out_said = NONE;
    fb->out_flow = fb->out_lo = fb->out_arc = fb->out_most = 0;
}

void field_snap_freeze(Field *f, const Simplex *s) {
    if (s->laid.card) refuse("field snapshot taken while simplex is laid on card");
    if (s->n_spent) refuse("field snapshot taken with un-restored simplex spend");
    size_t next_gen = f->snap.generation + 1;
    snap_release_card(f);
    snap_free_host(&f->snap);
    FieldSnap *sn = &f->snap;
    memset(sn, 0, sizeof *sn);
    sn->generation = next_gen;
    sn->wave = s->wave;
    sn->ground = s->ground;
    sn->n_ports = s->n_ports;
    sn->port_of_len = s->port_of_len;
    sn->n_v = s->n_v;
    sn->n_ex = s->ex.r.n;
    sn->n_fx = s->fx.r.n;
    sn->tally_len = s->tally_len;
    sn->tube_len = s->tube_len;
    sn->root_len = s->n_places;
    sn->deep_most = s->deep_most;
    sn->banded = s->banded;
    sn->band_first = s->band_first;
    sn->plain = s->plain;
    sn->resolved = s->resolved;
    sn->ground_ordered = !s->ground_unordered;

    sn->v_depth = nought(sn->n_v ? sn->n_v : 1, sizeof *sn->v_depth);
    sn->v_n = nought(sn->n_v ? sn->n_v : 1, sizeof *sn->v_n);
    sn->v_edges = nought(sn->n_v ? sn->n_v : 1, sizeof *sn->v_edges);
    sn->v_edge_len = nought(sn->n_v ? sn->n_v : 1, sizeof *sn->v_edge_len);
    sn->v_faces = nought(sn->n_v ? sn->n_v : 1, sizeof *sn->v_faces);
    sn->v_face_len = nought(sn->n_v ? sn->n_v : 1, sizeof *sn->v_face_len);
    sn->v_top = nought(sn->n_v ? sn->n_v : 1, sizeof *sn->v_top);
    sn->v_last = nought(sn->n_v ? sn->n_v : 1, sizeof *sn->v_last);
    for (size_t v = 0; v < sn->n_v; v++) {
        sn->v_depth[v] = field_of(&s->vx, v, V_DEPTH);
        sn->v_n[v] = field_of(&s->vx, v, V_N);
        sn->v_edges[v] = field_of(&s->vx, v, V_EDGES);
        sn->v_edge_len[v] = field_of(&s->vx, v, V_EDGE_LEN);
        sn->v_faces[v] = field_of(&s->vx, v, V_FACES);
        sn->v_face_len[v] = field_of(&s->vx, v, V_FACE_LEN);
        sn->v_top[v] = field_of(&s->vx, v, V_TOP);
        sn->v_last[v] = field_of(&s->vx, v, V_LAST);
    }

    sn->e_port = nought(sn->n_ex ? sn->n_ex : 1, sizeof *sn->e_port);
    sn->e_count = nought(sn->n_ex ? sn->n_ex : 1, sizeof *sn->e_count);
    for (size_t e = 0; e < sn->n_ex; e++) {
        sn->e_port[e] = field_of(&s->ex.r, e, E_PORT);
        sn->e_count[e] = field_of(&s->ex.r, e, E_COUNT);
    }

    sn->f_child = nought(sn->n_fx ? sn->n_fx : 1, sizeof *sn->f_child);
    sn->f_port = nought(sn->n_fx ? sn->n_fx : 1, sizeof *sn->f_port);
    for (size_t i = 0; i < sn->n_fx; i++) {
        sn->f_child[i] = field_of(&s->fx.r, i, F_CHILD);
        sn->f_port[i] = field_of(&s->fx.r, i, F_PORT);
    }

    sn->tally_once = nought(sn->tally_len ? sn->tally_len : 1, sizeof *sn->tally_once);
    sn->tally_twice = nought(sn->tally_len ? sn->tally_len : 1, sizeof *sn->tally_twice);
    for (size_t d = 0; d < sn->tally_len; d++) {
        sn->tally_once[d] = s->tally[d].once;
        sn->tally_twice[d] = s->tally[d].twice;
    }

    sn->tube_row_off = nought(sn->tube_len ? sn->tube_len : 1, sizeof *sn->tube_row_off);
    sn->tube_row_len = nought(sn->tube_len ? sn->tube_len : 1, sizeof *sn->tube_row_len);
    size_t cells = 0;
    for (size_t r = 0; r < sn->tube_len; r++) {
        sn->tube_row_off[r] = cells;
        sn->tube_row_len[r] = s->tube[r].len;
        cells = f_sum(cells, s->tube[r].len, "field tube cells");
    }
    sn->tube_cells = cells;
    sn->tube_carried = nought(cells ? cells : 1, sizeof *sn->tube_carried);
    sn->tube_missed = nought(cells ? cells : 1, sizeof *sn->tube_missed);
    for (size_t r = 0; r < sn->tube_len; r++) {
        size_t off = sn->tube_row_off[r];
        for (size_t c = 0; c < s->tube[r].len; c++) {
            sn->tube_carried[off + c] = s->tube[r].at[c].carried;
            sn->tube_missed[off + c] = s->tube[r].at[c].missed;
        }
    }

    sn->port_sym = nought(sn->n_ports ? sn->n_ports : 1, sizeof *sn->port_sym);
    sn->port_v = nought(sn->n_ports ? sn->n_ports : 1, sizeof *sn->port_v);
    if (sn->n_ports) {
        memcpy(sn->port_sym, s->port_sym, f_sz_bytes(sn->n_ports));
        memcpy(sn->port_v, s->port_v, f_sz_bytes(sn->n_ports));
    }
    sn->port_of = nought(sn->port_of_len ? sn->port_of_len : 1, sizeof *sn->port_of);
    if (sn->port_of_len) memcpy(sn->port_of, s->port_of, f_sz_bytes(sn->port_of_len));

    sn->ground_len = (sn->ground_ordered && sn->ground < sn->n_v) ? sn->v_edge_len[sn->ground] : 0;
    sn->ground_sums = nought(sn->ground_len ? sn->ground_len : 1, sizeof *sn->ground_sums);
    if (sn->ground_len) {
        if (s->ground_sums && s->ground_sums_cap >= sn->ground_len) {
            memcpy(sn->ground_sums, s->ground_sums, f_sz_bytes(sn->ground_len));
        } else {
            size_t goff = sn->v_edges[sn->ground];
            for (size_t j = 1; j <= sn->ground_len; j++) {
                size_t r = 0;
                for (size_t i = j - (j & (~j + 1)); i < j; i++)
                    r = f_sum(r, sn->e_count[goff + i], "field ground sums");
                sn->ground_sums[j - 1] = r;
            }
        }
    }

    sn->root_places = nought(sn->root_len ? sn->root_len : 1, sizeof *sn->root_places);
    if (sn->root_len) memcpy(sn->root_places, s->places, f_w_bytes(sn->root_len));
    snap_build_ground_index(sn);

    /* Expire all OPEN episodes and OPEN proposal sets belonging to prior snapshot generations,
     * discard any stale-snapshot pending commits that were not drained before the freeze, and
     * rebase live fibers onto the new snapshot so no stale overlay or proposal spans a snapshot mutation. */
    for (size_t i = 0; i < f->n_proposal_sets; i++) {
        FieldProposalSet *ps = &f->proposal_sets[i];
        if (ps->state == PSET_OPEN && ps->snap_gen != sn->generation) ps->state = PSET_EXPIRED;
    }
    size_t kept_pend = 0;
    for (size_t i = 0; i < f->n_pending; i++) {
        if (f->pending[i].snap_gen == sn->generation) f->pending[kept_pend++] = f->pending[i];
    }
    f->n_pending = kept_pend;
    for (size_t i = 0; i < f->n_episodes; i++) {
        FiberEpisode *ep = &f->episodes[i];
        if (ep->state == EP_OPEN && ep->snap_gen != sn->generation) {
            ep->state = EP_EXPIRED;
            ep->verdict = VERDICT_EXPIRED;
            f->expired_episodes++;
            size_t fidx = field_fiber_find(f, ep->origin_id);
            if (fidx != NONE && f->fibers[fidx].generation == ep->origin_gen) {
                ep->elapsed_ticks = f->fibers[fidx].local_clock - ep->opening_clock;
                f->fibers[fidx].expired_count++;
            }
        }
    }
    for (size_t i = 0; i < f->n_fibers; i++) {
        Fiber *fb = &f->fibers[i];
        fb->active_episode = NONE;
        fb->proposal_set_id = 0;
        fiber_clone_wave(fb, f, s);
    }

    snap_upload(f);
}

size_t field_fiber_find(const Field *f, size_t logical_id) {
    for (size_t i = 0; i < f->n_fibers; i++)
        if (f->fibers[i].logical_id == logical_id) return i;
    return NONE;
}

size_t field_fiber_add(Field *f, const Simplex *s, size_t logical_id, size_t commit_place, FiberMode mode) {
    if (field_fiber_find(f, logical_id) != NONE) refuse("duplicate fiber logical id");
    f->fibers = room_for(f->fibers, &f->fiber_cap, f->n_fibers + 1, sizeof *f->fibers);
    size_t idx = f->n_fibers++;
    Fiber *fb = &f->fibers[idx];
    memset(fb, 0, sizeof *fb);
    fb->logical_id = logical_id;
    fb->generation = 1;
    fb->commit_place = commit_place;
    fb->mode = mode;
    fb->clamped_sym = NONE;
    fb->active_episode = NONE;
    fiber_clone_wave(fb, f, s);
    return idx;
}

void field_fiber_recycle(Field *f, size_t idx, const Simplex *s, FiberMode mode) {
    if (idx >= f->n_fibers) refuse("fiber index out of range");
    Fiber *fb = &f->fibers[idx];
    for (size_t i = 0; i < f->n_episodes; i++) {
        FiberEpisode *ep = &f->episodes[i];
        if (ep->origin_id == fb->logical_id && ep->origin_gen == fb->generation && ep->state == EP_OPEN) {
            ep->state = EP_EXPIRED;
            ep->verdict = VERDICT_EXPIRED;
            ep->elapsed_ticks = fb->local_clock - ep->opening_clock;
            f->expired_episodes++;
            fb->expired_count++;
        }
    }
    size_t old_pset = fb->proposal_set_id;
    fb->generation++;
    fb->mode = mode;
    fb->clamped_sym = NONE;
    fb->proposal_set_id = 0;
    fb->active_episode = NONE;
    if (old_pset) {
        bool shared = false;
        for (size_t i = 0; i < f->n_fibers && !shared; i++)
            if (f->fibers[i].proposal_set_id == old_pset) shared = true;
        if (!shared) {
            for (size_t i = 0; i < f->n_proposal_sets; i++) {
                FieldProposalSet *ps = &f->proposal_sets[i];
                if (ps->set_id == old_pset && ps->state == PSET_OPEN) { ps->state = PSET_EXPIRED; break; }
            }
        }
    }
    fiber_clone_wave(fb, f, s);
}

void field_fiber_reverse_physical(Field *f) {
    for (size_t i = 0, j = f->n_fibers; i + 1 < j; i++, j--) {
        Fiber tmp = f->fibers[i];
        f->fibers[i] = f->fibers[j - 1];
        f->fibers[j - 1] = tmp;
    }
}

void field_fiber_set_mode(Field *f, size_t idx, FiberMode mode, size_t clamped_sym) {
    if (idx >= f->n_fibers) refuse("fiber index out of range");
    Fiber *fb = &f->fibers[idx];
    /* Mode discontinuity closes active proposal continuity so PROPOSE -> PROBE -> PROPOSE opens a fresh episode. */
    if (fb->mode != mode && fb->mode == FIBER_PROPOSE) fb->active_episode = NONE;
    fb->mode = mode;
    fb->clamped_sym = clamped_sym;
}

void field_fiber_set_ext_drive(Field *f, size_t idx, const size_t *drive, size_t n) {
    if (idx >= f->n_fibers) refuse("fiber index out of range");
    Fiber *fb = &f->fibers[idx];
    if (!drive || !n) {
        fb->ext_drive_len = 0;
        return;
    }
    fb->ext_drive = room_for(fb->ext_drive, &fb->ext_drive_cap, n, sizeof *fb->ext_drive);
    memcpy(fb->ext_drive, drive, f_sz_bytes(n));
    fb->ext_drive_len = n;
}

void field_fiber_open_clock(Field *f, size_t idx, size_t v) {
    if (idx >= f->n_fibers) refuse("fiber index out of range");
    Fiber *fb = &f->fibers[idx];
    for (size_t i = 0; i < fb->n_open; i++) {
        if (fb->openings[i].v == v) {
            fb->openings[i].snap_gen = f->snap.generation;
            fb->openings[i].clock = fb->local_clock;
            return;
        }
    }
    fb->openings = room_for(fb->openings, &fb->open_cap, fb->n_open + 1, sizeof *fb->openings);
    fb->openings[fb->n_open++] = (FiberOpening){v, f->snap.generation, fb->local_clock};
}

size_t field_fiber_elapsed(const Field *f, size_t idx, size_t v) {
    if (idx >= f->n_fibers) refuse("fiber index out of range");
    const Fiber *fb = &f->fibers[idx];
    for (size_t i = 0; i < fb->n_open; i++) {
        if (fb->openings[i].v == v && fb->openings[i].snap_gen == f->snap.generation)
            return fb->local_clock - fb->openings[i].clock;
    }
    return NONE;
}

/* ---- double-buffered, target-generation-stamped canonically ordered peer mailboxes --------------------------------------- */

void field_mail_send(Field *f, size_t sender_idx, size_t target_logical_id, size_t sym, size_t payload) {
    if (sender_idx >= f->n_fibers) refuse("mail sender out of range");
    Fiber *src = &f->fibers[sender_idx];
    size_t tidx = field_fiber_find(f, target_logical_id);
    size_t tgen = tidx != NONE ? f->fibers[tidx].generation : NONE;
    f->outbox = room_for(f->outbox, &f->outbox_cap, f->n_outbox + 1, sizeof *f->outbox);
    FiberMail *slot = &f->outbox[f->n_outbox++];
    memset(slot, 0, sizeof *slot);
    slot->sender_id = src->logical_id;
    slot->target_id = target_logical_id;
    slot->sender_gen = src->generation;
    slot->target_gen = tgen;
    slot->seq = ++src->mail_seq;
    slot->sym = sym;
    slot->payload = payload;
    slot->provenance = PROV_PEER;
}

static bool mail_before(const FiberMail *a, const FiberMail *b) {
    if (a->target_id != b->target_id) return a->target_id < b->target_id;
    if (a->sender_id != b->sender_id) return a->sender_id < b->sender_id;
    return a->seq < b->seq;
}

static void mail_sort(FiberMail *a, FiberMail *tmp, size_t n) {
    if (n <= 1) return;
    size_t mid = n >> 1;
    mail_sort(a, tmp, mid);
    mail_sort(a + mid, tmp + mid, n - mid);
    size_t i = 0, j = mid, k = 0;
    while (i < mid && j < n) memcpy(&tmp[k++], mail_before(&a[i], &a[j]) ? &a[i++] : &a[j++], sizeof *tmp);
    while (i < mid) memcpy(&tmp[k++], &a[i++], sizeof *tmp);
    while (j < n) memcpy(&tmp[k++], &a[j++], sizeof *tmp);
    memcpy(a, tmp, n * sizeof *a);
}

void field_mail_deliver(Field *f) {
    if (!f->n_outbox) return;
    FiberMail *tmp = nought(f->n_outbox, sizeof *tmp);
    mail_sort(f->outbox, tmp, f->n_outbox);
    free(tmp);
    for (size_t i = 0; i < f->n_outbox; i++) {
        const FiberMail *m = &f->outbox[i];
        size_t tidx = field_fiber_find(f, m->target_id);
        if (tidx == NONE) continue;
        Fiber *dst = &f->fibers[tidx];
        /* Drop mail addressed to a retired target generation (recycled fiber identity). */
        if (m->target_gen != dst->generation) continue;
        dst->inbox = room_for(dst->inbox, &dst->inbox_cap, dst->n_inbox + 1, sizeof *dst->inbox);
        memcpy(&dst->inbox[dst->n_inbox++], m, sizeof *m);
    }
    f->n_outbox = 0;
}

/* ---- generation- & snapshot-stamped episodes, proposal sets, & distinct external-authority seals ------------------------- */

static FieldProposalSet *proposal_set_find(Field *f, size_t set_id) {
    if (!set_id) return NULL;
    for (size_t i = 0; i < f->n_proposal_sets; i++)
        if (f->proposal_sets[i].set_id == set_id) return &f->proposal_sets[i];
    return NULL;
}

size_t field_proposal_set_begin(Field *f, size_t commit_place) {
    f->proposal_sets = room_for(f->proposal_sets, &f->pset_cap, f->n_proposal_sets + 1, sizeof *f->proposal_sets);
    size_t set_id = f->next_proposal_set_id++;
    f->proposal_sets[f->n_proposal_sets++] = (FieldProposalSet){
        .set_id = set_id,
        .snap_gen = f->snap.generation,
        .commit_place = commit_place,
        .opening_epoch = f->step_epoch,
        .winner_episode_id = 0,
        .authority_id = NONE,
        .state = PSET_OPEN,
        .drained = false
    };
    return set_id;
}

void field_fiber_set_proposal_set(Field *f, size_t idx, size_t set_id) {
    if (idx >= f->n_fibers) refuse("fiber index out of range");
    Fiber *fb = &f->fibers[idx];
    if (set_id) {
        const FieldProposalSet *ps = proposal_set_find(f, set_id);
        if (!ps || ps->state != PSET_OPEN || ps->snap_gen != f->snap.generation)
            refuse("proposal set not open on active snapshot");
    }
    if (fb->proposal_set_id != set_id) fb->active_episode = NONE;
    fb->proposal_set_id = set_id;
}

static size_t episode_ensure(Field *f, Fiber *fb, size_t opening_epoch) {
    if (fb->active_episode != NONE && fb->active_episode < f->n_episodes) {
        FiberEpisode *ep = &f->episodes[fb->active_episode];
        if (ep->state == EP_OPEN && ep->origin_id == fb->logical_id && ep->origin_gen == fb->generation &&
            ep->snap_gen == f->snap.generation && ep->proposal_set_id == fb->proposal_set_id)
            return fb->active_episode;
    }
    f->episodes = room_for(f->episodes, &f->ep_cap, f->n_episodes + 1, sizeof *f->episodes);
    size_t eidx = f->n_episodes++;
    FiberEpisode *ep = &f->episodes[eidx];
    memset(ep, 0, sizeof *ep);
    ep->origin_id = fb->logical_id;
    ep->origin_gen = fb->generation;
    ep->snap_gen = f->snap.generation;
    ep->episode_id = f->next_episode_id++;
    ep->seq_id = 0;
    ep->authority_id = NONE;
    ep->proposal_set_id = fb->proposal_set_id;
    ep->commit_place = fb->commit_place;
    ep->opening_clock = fb->local_clock;
    ep->opening_epoch = opening_epoch;
    ep->pre_wave = f->snap.wave;
    ep->state = EP_OPEN;
    ep->verdict = VERDICT_NONE;
    fb->active_episode = eidx;
    return eidx;
}

static void episode_record(FiberEpisode *ep, size_t sym, size_t flow, size_t arc, size_t most) {
    if (ep->n_syms + 1 > ep->cap) {
        size_t ncap = room_past(ep->n_syms + 1);
        ep->syms = resized(ep->syms, ncap, sizeof *ep->syms);
        ep->pre_flow = resized(ep->pre_flow, ncap, sizeof *ep->pre_flow);
        ep->pre_arc = resized(ep->pre_arc, ncap, sizeof *ep->pre_arc);
        ep->pre_most = resized(ep->pre_most, ncap, sizeof *ep->pre_most);
        ep->cap = ncap;
    }
    ep->syms[ep->n_syms] = sym;
    ep->pre_flow[ep->n_syms] = flow;
    ep->pre_arc[ep->n_syms] = arc;
    ep->pre_most[ep->n_syms] = most;
    ep->n_syms++;
    ep->seq_id = ep->n_syms;
}

static void commit_push(Field *f, size_t logical_id, size_t commit_place, size_t step_seq,
                        size_t episode_id, size_t sub_seq, size_t sym, size_t proposal_set_id) {
    if (sym == NONE) return;
    f->pending = room_for(f->pending, &f->pend_cap, f->n_pending + 1, sizeof *f->pending);
    f->pending[f->n_pending++] = (FieldCommit){logical_id, commit_place, step_seq, episode_id, sub_seq, sym, proposal_set_id, f->snap.generation};
}

SealStatus field_seal(Field *f, FiberProvenance prov, size_t authority_id, size_t origin_id, size_t origin_gen,
                      size_t episode_id, size_t seq_id, FiberVerdict verdict) {
    if (verdict == VERDICT_NONE) return SEAL_DENY_STALE;
    /* Separate direction, provenance, and write authority: peer echoes and self-seals NEVER authorize. */
    if (prov != PROV_EXTERNAL || authority_id == origin_id || authority_id == NONE) return SEAL_DENY_AUTH;

    FiberEpisode *ep = NULL;
    for (size_t i = 0; i < f->n_episodes; i++) {
        if (f->episodes[i].episode_id == episode_id) {
            ep = &f->episodes[i];
            break;
        }
    }
    if (!ep) return SEAL_DENY_STALE;
    if (ep->origin_id != origin_id || ep->origin_gen != origin_gen || ep->seq_id != seq_id)
        return SEAL_DENY_STALE;

    /* Reject seals targeting an outdated snapshot generation. */
    if (ep->snap_gen != f->snap.generation) {
        if (ep->state == EP_OPEN) {
            ep->state = EP_EXPIRED;
            ep->verdict = VERDICT_EXPIRED;
            f->expired_episodes++;
        }
        return SEAL_DENY_STALE;
    }

    /* Check whether originating fiber was recycled to a newer generation (stale episode). */
    size_t fidx = field_fiber_find(f, origin_id);
    if (fidx != NONE && f->fibers[fidx].generation != origin_gen) {
        if (ep->state == EP_OPEN) {
            ep->state = EP_EXPIRED;
            ep->verdict = VERDICT_EXPIRED;
            f->expired_episodes++;
        }
        return SEAL_DENY_STALE;
    }

    /* Idempotent duplicate seal: once closed, a repeated seal changes nothing. */
    if (ep->state != EP_OPEN) return SEAL_NOOP_DUP;

    /* If episode belongs to an explicit proposal set, deny late seals after the set has closed/expired. */
    FieldProposalSet *ps = ep->proposal_set_id ? proposal_set_find(f, ep->proposal_set_id) : NULL;
    if (ep->proposal_set_id && (!ps || ps->state != PSET_OPEN || ps->snap_gen != f->snap.generation))
        return SEAL_DENY_STALE;

    ep->authority_id = authority_id;
    ep->verdict = verdict;
    if (fidx != NONE) {
        ep->elapsed_ticks = f->fibers[fidx].local_clock - ep->opening_clock;
        if (f->fibers[fidx].active_episode == (size_t)(ep - f->episodes)) f->fibers[fidx].active_episode = NONE;
    }

    if (verdict == VERDICT_ACCEPT) {
        ep->state = EP_ACCEPTED;
        f->accepted_episodes++;
        if (fidx != NONE) f->fibers[fidx].accepted_count++;
        /* Proposal-set members record answer validity without pushing to pending until field_proposal_set_close()
         * closes/expires all siblings so competing alternatives are never concatenated as consecutive facts. */
        if (!ep->proposal_set_id) {
            for (size_t k = 0; k < ep->n_syms; k++)
                commit_push(f, ep->origin_id, ep->commit_place, ep->opening_epoch, ep->episode_id, k, ep->syms[k], 0);
        }
        return SEAL_OK_ACCEPTED;
    }
    if (verdict == VERDICT_REJECT) {
        ep->state = EP_REJECTED;
        f->rejected_episodes++;
        if (fidx != NONE) f->fibers[fidx].rejected_count++;
        /* Explicit rejection NEVER replays the continuation as accepted hearing. */
        return SEAL_OK_REJECTED;
    }
    ep->state = EP_EXPIRED;
    f->expired_episodes++;
    if (fidx != NONE) f->fibers[fidx].expired_count++;
    return SEAL_OK_EXPIRED;
}

SealStatus field_proposal_set_close(Field *f, FiberProvenance prov, size_t authority_id,
                                    size_t set_id, size_t winner_episode_id) {
    if (prov != PROV_EXTERNAL || authority_id == NONE) return SEAL_DENY_AUTH;
    FieldProposalSet *ps = proposal_set_find(f, set_id);
    if (!ps) return SEAL_DENY_STALE;

    /* Stale snapshot generation expires the proposal set and all its open siblings with zero commits. */
    if (ps->snap_gen != f->snap.generation) {
        if (ps->state == PSET_OPEN) {
            ps->state = PSET_EXPIRED;
            for (size_t i = 0; i < f->n_episodes; i++) {
                FiberEpisode *ep = &f->episodes[i];
                if (ep->proposal_set_id == set_id && ep->state == EP_OPEN) {
                    ep->state = EP_EXPIRED;
                    ep->verdict = VERDICT_EXPIRED;
                    f->expired_episodes++;
                }
            }
        }
        return SEAL_DENY_STALE;
    }
    if (ps->state != PSET_OPEN) return SEAL_NOOP_DUP;

    FiberEpisode *win = NULL;
    if (winner_episode_id) {
        for (size_t i = 0; i < f->n_episodes; i++) {
            if (f->episodes[i].episode_id == winner_episode_id) {
                win = &f->episodes[i];
                break;
            }
        }
        if (!win || win->proposal_set_id != set_id || win->snap_gen != f->snap.generation)
            return SEAL_DENY_STALE;
        if (authority_id == win->origin_id) return SEAL_DENY_AUTH;
        size_t wfidx = field_fiber_find(f, win->origin_id);
        if (wfidx != NONE && f->fibers[wfidx].generation != win->origin_gen) return SEAL_DENY_STALE;
        if (win->state == EP_REJECTED || win->state == EP_EXPIRED) return SEAL_DENY_STALE;
        if (win->state == EP_OPEN) {
            win->authority_id = authority_id;
            win->state = EP_ACCEPTED;
            win->verdict = VERDICT_ACCEPT;
            f->accepted_episodes++;
            if (wfidx != NONE) {
                win->elapsed_ticks = f->fibers[wfidx].local_clock - win->opening_clock;
                f->fibers[wfidx].accepted_count++;
                if (f->fibers[wfidx].active_episode == (size_t)(win - f->episodes))
                    f->fibers[wfidx].active_episode = NONE;
            }
        }
    }

    /* Atomically close/expire every remaining OPEN sibling before queueing the single winner. */
    for (size_t i = 0; i < f->n_episodes; i++) {
        FiberEpisode *ep = &f->episodes[i];
        if (ep->proposal_set_id != set_id || ep == win) continue;
        if (ep->state == EP_OPEN) {
            ep->authority_id = authority_id;
            ep->state = EP_EXPIRED;
            ep->verdict = VERDICT_EXPIRED;
            f->expired_episodes++;
            size_t fidx = field_fiber_find(f, ep->origin_id);
            if (fidx != NONE && f->fibers[fidx].generation == ep->origin_gen) {
                ep->elapsed_ticks = f->fibers[fidx].local_clock - ep->opening_clock;
                f->fibers[fidx].expired_count++;
                if (f->fibers[fidx].active_episode == i) f->fibers[fidx].active_episode = NONE;
            }
        }
    }
    for (size_t i = 0; i < f->n_fibers; i++)
        if (f->fibers[i].proposal_set_id == set_id) f->fibers[i].proposal_set_id = 0;

    ps->authority_id = authority_id;
    ps->winner_episode_id = winner_episode_id;
    ps->state = winner_episode_id ? PSET_CLOSED : PSET_EXPIRED;
    if (win) {
        for (size_t k = 0; k < win->n_syms; k++)
            commit_push(f, win->origin_id, ps->commit_place, ps->opening_epoch, win->episode_id, k, win->syms[k], set_id);
        return SEAL_OK_ACCEPTED;
    }
    return SEAL_OK_EXPIRED;
}

/* ---- unified GPU/CPU multi-fiber step ------------------------------------------------------------------------------------ */

static size_t *canonical_fiber_order(const Field *f) {
    size_t L = f->n_fibers;
    size_t *order = nought(L ? L : 1, sizeof *order);
    for (size_t i = 0; i < L; i++) {
        size_t j = i;
        while (j > 0 && f->fibers[order[j - 1]].logical_id > f->fibers[i].logical_id) {
            order[j] = order[j - 1];
            j--;
        }
        order[j] = i;
    }
    return order;
}

void field_step_many(Field *f, size_t steps) {
    if (!f->card) refuse("field_step requires a card (card_here or device)");
    if (!f->n_fibers || !steps) return;
    if (!f->snap.on_card) snap_upload(f);

    const FieldSnap *sn = &f->snap;
    size_t L = f->n_fibers;
    size_t pad = 1 + 1 + 1 + 1;
    size_t sparse_thresh = (size_t)1 << (1 << (1 + 1 + 1));
    bool use_resolved = sn->resolved && !sn->plain;
    bool use_sparse = sn->ground_ordered && !use_resolved && (f->force_sparse || sn->n_ports > sparse_thresh);
    bool any_free = false, any_ext = false;
    for (size_t i = 0; i < L; i++) {
        if (f->fibers[i].mode == FIBER_NAVIGATE || f->fibers[i].mode == FIBER_PROPOSE) any_free = true;
        if (f->fibers[i].ext_drive_len == sn->n_ports && sn->n_ports) any_ext = true;
    }
    size_t port_s = use_sparse ? 1 : (sn->n_ports ? sn->n_ports : 1);
    size_t ord_s = use_resolved ? port_s : 1;
    size_t sp_free = (size_t)1 << (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1);
    size_t sp_clamped = (size_t)1 << (1 + 1 + 1 + 1 + 1 + 1);
    size_t sp_s = use_sparse ? (any_free ? sp_free : sp_clamped) : 1;
    if (use_sparse && any_free && f->d_alloc && f->d_cap_sp > sp_s) sp_s = f->d_cap_sp;

    size_t max_act_in = 0, max_prev_in = 0, max_spill_in = 0, max_se_in = 0, max_sv_in = 0, max_st_in = 0;
    for (size_t i = 0; i < L; i++) {
        const Fiber *fb = &f->fibers[i];
        if (fb->act_len > max_act_in) max_act_in = fb->act_len;
        if (fb->prev_len > max_prev_in) max_prev_in = fb->prev_len;
        if (fb->spill_len > max_spill_in) max_spill_in = fb->spill_len;
        if (fb->n_se > max_se_in) max_se_in = fb->n_se;
        if (fb->n_sv > max_sv_in) max_sv_in = fb->n_sv;
        if (fb->n_st > max_st_in) max_st_in = fb->n_st;
    }
    size_t base_act = max_act_in > max_prev_in ? max_act_in : max_prev_in;
    size_t se_pad = pad + pad;
    size_t act_s = f_sum(base_act, pad + pad + pad, "field act");
    size_t spill_s = f_sum(max_spill_in, f_sum(steps >> (1 + 1), pad + pad, "field spill"), "field spill");
    size_t se_s = f_sum(max_se_in, f_sum(f_prod(steps, se_pad, "field se"), se_pad, "field se"), "field se");
    size_t sv_s = f_sum(max_sv_in, f_sum(f_prod(steps, se_pad, "field sv"), se_pad, "field sv"), "field sv");
    size_t st_s = sn->tally_len > max_st_in ? sn->tally_len : f_sum(max_st_in, pad, "field st");
    if (!st_s) st_s = pad;

    for (;;) {
        batch_ensure_card(f, L, steps, act_s, port_s, ord_s, sp_s, spill_s, se_s, sv_s, st_s);
        size_t *h_mode = nought(L, sizeof *h_mode);
        size_t *h_csym = nought(L, sizeof *h_csym);
        size_t *h_rem = nought(L, sizeof *h_rem);
        size_t *h_rcur = nought(L, sizeof *h_rcur);
        size_t *h_splen = nought(L, sizeof *h_splen);
        size_t *h_alen = nought(L, sizeof *h_alen);
        size_t *h_plen = nought(L, sizeof *h_plen);
        size_t *h_nse = nought(L, sizeof *h_nse);
        size_t *h_nsv = nought(L, sizeof *h_nsv);
        size_t *h_nst = nought(L, sizeof *h_nst);
        size_t *h_ext_len = nought(L, sizeof *h_ext_len);
        size_t *h_ovf = nought(L, sizeof *h_ovf);

        size_t *h_ext_drv = (!use_sparse && any_ext) ? nought(f_prod(L, port_s, "field ext drive"), sizeof *h_ext_drv) : NULL;
        word *h_spill = max_spill_in ? nought(f_prod(L, max_spill_in, "field spill"), sizeof *h_spill) : NULL;
        size_t *h_act = max_act_in ? nought(f_prod(L, max_act_in, "field act"), sizeof *h_act) : NULL;
        size_t *h_prev = max_prev_in ? nought(f_prod(L, max_prev_in, "field prev"), sizeof *h_prev) : NULL;
        size_t *h_sev = max_se_in ? nought(f_prod(L, max_se_in, "field se"), sizeof *h_sev) : NULL;
        size_t *h_see = max_se_in ? nought(f_prod(L, max_se_in, "field se"), sizeof *h_see) : NULL;
        size_t *h_sed = max_se_in ? nought(f_prod(L, max_se_in, "field se"), sizeof *h_sed) : NULL;
        size_t *h_svv = max_sv_in ? nought(f_prod(L, max_sv_in, "field sv"), sizeof *h_svv) : NULL;
        size_t *h_svt = max_sv_in ? nought(f_prod(L, max_sv_in, "field sv"), sizeof *h_svt) : NULL;
        size_t *h_svtop = max_sv_in ? nought(f_prod(L, max_sv_in, "field sv"), sizeof *h_svtop) : NULL;
        size_t *h_std = max_st_in ? nought(f_prod(L, max_st_in, "field st"), sizeof *h_std) : NULL;
        size_t *h_stoa = max_st_in ? nought(f_prod(L, max_st_in, "field st"), sizeof *h_stoa) : NULL;
        size_t *h_stos = max_st_in ? nought(f_prod(L, max_st_in, "field st"), sizeof *h_stos) : NULL;
        size_t *h_stta = max_st_in ? nought(f_prod(L, max_st_in, "field st"), sizeof *h_stta) : NULL;
        size_t *h_stts = max_st_in ? nought(f_prod(L, max_st_in, "field st"), sizeof *h_stts) : NULL;

        for (size_t i = 0; i < L; i++) {
            const Fiber *fb = &f->fibers[i];
            h_mode[i] = (size_t)fb->mode;
            h_csym[i] = fb->clamped_sym;
            h_rem[i] = fb->remainder;
            h_rcur[i] = fb->root_cursor;
            h_splen[i] = fb->spill_len;
            for (size_t k = 0; k < fb->spill_len; k++) h_spill[k * L + i] = fb->spill[k];
            h_alen[i] = fb->act_len;
            for (size_t k = 0; k < fb->act_len; k++) h_act[k * L + i] = fb->act[k];
            h_plen[i] = fb->prev_len;
            for (size_t k = 0; k < fb->prev_len; k++) h_prev[k * L + i] = fb->prev[k];
            h_nse[i] = fb->n_se;
            for (size_t k = 0; k < fb->n_se; k++) {
                size_t at = k * L + i;
                h_sev[at] = fb->se[k].v, h_see[at] = fb->se[k].e, h_sed[at] = fb->se[k].delta;
            }
            h_nsv[i] = fb->n_sv;
            for (size_t k = 0; k < fb->n_sv; k++) {
                size_t at = k * L + i;
                h_svv[at] = fb->sv[k].v, h_svt[at] = fb->sv[k].total, h_svtop[at] = fb->sv[k].top;
            }
            h_nst[i] = fb->n_st;
            for (size_t k = 0; k < fb->n_st; k++) {
                size_t at = k * L + i;
                h_std[at] = fb->st[k].depth;
                h_stoa[at] = fb->st[k].once_add, h_stos[at] = fb->st[k].once_sub;
                h_stta[at] = fb->st[k].twice_add, h_stts[at] = fb->st[k].twice_sub;
            }
            if (h_ext_drv && fb->ext_drive_len == sn->n_ports && sn->n_ports) {
                h_ext_len[i] = sn->n_ports;
                for (size_t p = 0; p < sn->n_ports; p++) h_ext_drv[p * L + i] = fb->ext_drive[p];
            }
        }

        Card *c = f->card;
        card_put(c, f->d_mode, h_mode, f_sz_bytes(L));
        card_put(c, f->d_clamped_sym, h_csym, f_sz_bytes(L));
        card_put(c, f->d_rem, h_rem, f_sz_bytes(L));
        card_put(c, f->d_root_cursor, h_rcur, f_sz_bytes(L));
        card_put(c, f->d_spill_len, h_splen, f_sz_bytes(L));
        if (max_spill_in) card_put(c, f->d_spill, h_spill, f_w_bytes(f_prod(L, max_spill_in, "field spill")));
        card_put(c, f->d_act_len, h_alen, f_sz_bytes(L));
        if (max_act_in) card_put(c, f->d_act, h_act, f_sz_bytes(f_prod(L, max_act_in, "field act")));
        card_put(c, f->d_prev_len, h_plen, f_sz_bytes(L));
        if (max_prev_in) card_put(c, f->d_prev, h_prev, f_sz_bytes(f_prod(L, max_prev_in, "field prev")));
        card_put(c, f->d_n_se, h_nse, f_sz_bytes(L));
        if (max_se_in) {
            size_t nb = f_sz_bytes(f_prod(L, max_se_in, "field se"));
            card_put(c, f->d_se_v, h_sev, nb), card_put(c, f->d_se_e, h_see, nb), card_put(c, f->d_se_d, h_sed, nb);
        }
        card_put(c, f->d_n_sv, h_nsv, f_sz_bytes(L));
        if (max_sv_in) {
            size_t nb = f_sz_bytes(f_prod(L, max_sv_in, "field sv"));
            card_put(c, f->d_sv_v, h_svv, nb), card_put(c, f->d_sv_tot, h_svt, nb), card_put(c, f->d_sv_top, h_svtop, nb);
        }
        card_put(c, f->d_n_st, h_nst, f_sz_bytes(L));
        if (max_st_in) {
            size_t nb = f_sz_bytes(f_prod(L, max_st_in, "field st"));
            card_put(c, f->d_st_d, h_std, nb), card_put(c, f->d_st_oa, h_stoa, nb), card_put(c, f->d_st_os, h_stos, nb);
            card_put(c, f->d_st_ta, h_stta, nb), card_put(c, f->d_st_ts, h_stts, nb);
        }
        card_put(c, f->d_ext_drive_len, h_ext_len, f_sz_bytes(L));
        if (h_ext_drv) card_put(c, f->d_ext_drive, h_ext_drv, f_sz_bytes(f_prod(L, port_s, "field ext drive")));
        card_put(c, f->d_overflow, h_ovf, f_sz_bytes(L));

        free(h_ext_drv), free(h_ext_len);
        free(h_spill), free(h_act), free(h_prev);
        free(h_sev), free(h_see), free(h_sed);
        free(h_svv), free(h_svt), free(h_svtop);
        free(h_std), free(h_stoa), free(h_stos), free(h_stta), free(h_stts);

        FieldOps ops = {
            .wave = sn->wave, .ground = sn->ground, .n_ports = sn->n_ports, .port_of_len = sn->port_of_len,
            .n_v = sn->n_v, .tally_len = sn->tally_len, .tube_len = sn->tube_len, .root_len = sn->root_len,
            .deep_most = sn->deep_most, .plain = sn->plain ? 1 : 0, .resolved = use_resolved ? 1 : 0,
            .banded = sn->banded, .band_first = sn->band_first, .ground_len = sn->ground_len,
            .g_blk1_len = sn->g_blk1_len, .g_blk2_len = sn->g_blk2_len, .n_hubs = sn->n_hubs, .sparse = use_sparse ? 1 : 0,
            .n_lanes = L, .steps = steps,
            .act_stride = act_s, .port_stride = port_s, .sp_stride = sp_s, .spill_stride = spill_s,
            .se_stride = se_s, .sv_stride = sv_s, .st_stride = st_s,
            .v_depth = sn->d_v_depth, .v_n = sn->d_v_n, .v_edges = sn->d_v_edges, .v_edge_len = sn->d_v_edge_len,
            .v_faces = sn->d_v_faces, .v_face_len = sn->d_v_face_len, .v_top = sn->d_v_top, .v_last = sn->d_v_last,
            .e_port = sn->d_e_port, .e_count = sn->d_e_count, .f_child = sn->d_f_child, .f_port = sn->d_f_port,
            .tally_once = sn->d_tally_once, .tally_twice = sn->d_tally_twice,
            .tube_carried = sn->d_tube_carried, .tube_missed = sn->d_tube_missed,
            .tube_row_off = sn->d_tube_row_off, .tube_row_len = sn->d_tube_row_len,
            .port_sym = sn->d_port_sym, .port_v = sn->d_port_v, .port_of = sn->d_port_of,
            .ground_sums = sn->d_ground_sums, .root_places = sn->d_root_places,
            .g_pref = sn->d_g_pref, .g_ord_port = sn->d_g_ord_port, .g_ord_cnt = sn->d_g_ord_cnt,
            .g_blk_max1 = sn->d_g_blk_max1, .g_blk_max2 = sn->d_g_blk_max2, .g_blk_run = sn->d_g_blk_run,
            .hub_v = sn->d_hub_v, .hub_off = sn->d_hub_off, .hub_pref = sn->d_hub_pref,
            .hub_ord_port = sn->d_hub_ord_port, .hub_ord_cnt = sn->d_hub_ord_cnt,
            .mode = f->d_mode, .clamped_sym = f->d_clamped_sym, .rem = f->d_rem, .root_cursor = f->d_root_cursor,
            .spill = f->d_spill, .spill_len = f->d_spill_len,
            .act = f->d_act, .act_len = f->d_act_len, .prev = f->d_prev, .prev_len = f->d_prev_len,
            .chain = f->d_chain, .flow = f->d_flow, .drive = f->d_drive,
            .ord_f = f->d_ord_f, .ord_p = f->d_ord_p, .sp_port = f->d_sp_port, .sp_flow = f->d_sp_flow,
            .ext_drive = f->d_ext_drive, .ext_drive_len = f->d_ext_drive_len,
            .se_v = f->d_se_v, .se_e = f->d_se_e, .se_d = f->d_se_d, .n_se = f->d_n_se,
            .sv_v = f->d_sv_v, .sv_tot = f->d_sv_tot, .sv_top = f->d_sv_top, .n_sv = f->d_n_sv,
            .st_d = f->d_st_d, .st_oa = f->d_st_oa, .st_os = f->d_st_os, .st_ta = f->d_st_ta, .st_ts = f->d_st_ts,
            .n_st = f->d_n_st,
            .trace_sym = f->d_trace_sym, .trace_port = f->d_trace_port, .trace_said = f->d_trace_said,
            .trace_flow = f->d_trace_flow, .trace_lo = f->d_trace_lo, .trace_arc = f->d_trace_arc,
            .trace_most = f->d_trace_most, .overflow = f->d_overflow
        };
        void *args[] = {&ops};
        card_run(c, "field_fiber_step", L, args);
        card_wait(c);

        card_get(c, h_ovf, f->d_overflow, f_sz_bytes(L));
        size_t ovf_mask = 0;
        for (size_t i = 0; i < L; i++) ovf_mask |= h_ovf[i];
        if (ovf_mask) {
            free(h_mode), free(h_csym), free(h_rem), free(h_rcur), free(h_splen);
            free(h_alen), free(h_plen), free(h_nse), free(h_nsv), free(h_nst), free(h_ovf);
            if (ovf_mask & 1) act_s <<= 1;
            if (ovf_mask & ((size_t)1 << 1)) spill_s <<= 1;
            if (use_sparse && (ovf_mask & ((size_t)1 << (1 + 1)))) sp_s <<= 1;
            if (ovf_mask & ((size_t)1 << (1 + 1 + 1))) se_s <<= 1;
            if (ovf_mask & ((size_t)1 << (1 + 1 + 1 + 1))) sv_s <<= 1;
            if (ovf_mask & ((size_t)1 << (1 + 1 + 1 + 1 + 1))) st_s <<= 1;
            continue;
        }

        card_get(c, h_rem, f->d_rem, f_sz_bytes(L));
        card_get(c, h_rcur, f->d_root_cursor, f_sz_bytes(L));
        card_get(c, h_splen, f->d_spill_len, f_sz_bytes(L));
        card_get(c, h_alen, f->d_act_len, f_sz_bytes(L));
        card_get(c, h_plen, f->d_prev_len, f_sz_bytes(L));
        card_get(c, h_nse, f->d_n_se, f_sz_bytes(L));
        card_get(c, h_nsv, f->d_n_sv, f_sz_bytes(L));
        card_get(c, h_nst, f->d_n_st, f_sz_bytes(L));

        size_t max_spill_out = 0, max_act_out = 0, max_prev_out = 0, max_se_out = 0, max_sv_out = 0, max_st_out = 0;
        for (size_t i = 0; i < L; i++) {
            if (h_splen[i] > max_spill_out) max_spill_out = h_splen[i];
            if (h_alen[i] > max_act_out) max_act_out = h_alen[i];
            if (h_plen[i] > max_prev_out) max_prev_out = h_plen[i];
            if (h_nse[i] > max_se_out) max_se_out = h_nse[i];
            if (h_nsv[i] > max_sv_out) max_sv_out = h_nsv[i];
            if (h_nst[i] > max_st_out) max_st_out = h_nst[i];
        }

        h_spill = max_spill_out ? nought(f_prod(L, max_spill_out, "field spill"), sizeof *h_spill) : NULL;
        h_act = max_act_out ? nought(f_prod(L, max_act_out, "field act"), sizeof *h_act) : NULL;
        h_prev = max_prev_out ? nought(f_prod(L, max_prev_out, "field prev"), sizeof *h_prev) : NULL;
        h_sev = max_se_out ? nought(f_prod(L, max_se_out, "field se"), sizeof *h_sev) : NULL;
        h_see = max_se_out ? nought(f_prod(L, max_se_out, "field se"), sizeof *h_see) : NULL;
        h_sed = max_se_out ? nought(f_prod(L, max_se_out, "field se"), sizeof *h_sed) : NULL;
        h_svv = max_sv_out ? nought(f_prod(L, max_sv_out, "field sv"), sizeof *h_svv) : NULL;
        h_svt = max_sv_out ? nought(f_prod(L, max_sv_out, "field sv"), sizeof *h_svt) : NULL;
        h_svtop = max_sv_out ? nought(f_prod(L, max_sv_out, "field sv"), sizeof *h_svtop) : NULL;
        h_std = max_st_out ? nought(f_prod(L, max_st_out, "field st"), sizeof *h_std) : NULL;
        h_stoa = max_st_out ? nought(f_prod(L, max_st_out, "field st"), sizeof *h_stoa) : NULL;
        h_stos = max_st_out ? nought(f_prod(L, max_st_out, "field st"), sizeof *h_stos) : NULL;
        h_stta = max_st_out ? nought(f_prod(L, max_st_out, "field st"), sizeof *h_stta) : NULL;
        h_stts = max_st_out ? nought(f_prod(L, max_st_out, "field st"), sizeof *h_stts) : NULL;

        if (max_spill_out) card_get(c, h_spill, f->d_spill, f_w_bytes(f_prod(L, max_spill_out, "field spill")));
        if (max_act_out) card_get(c, h_act, f->d_act, f_sz_bytes(f_prod(L, max_act_out, "field act")));
        if (max_prev_out) card_get(c, h_prev, f->d_prev, f_sz_bytes(f_prod(L, max_prev_out, "field prev")));
        if (max_se_out) {
            size_t nb = f_sz_bytes(f_prod(L, max_se_out, "field se"));
            card_get(c, h_sev, f->d_se_v, nb), card_get(c, h_see, f->d_se_e, nb), card_get(c, h_sed, f->d_se_d, nb);
        }
        if (max_sv_out) {
            size_t nb = f_sz_bytes(f_prod(L, max_sv_out, "field sv"));
            card_get(c, h_svv, f->d_sv_v, nb), card_get(c, h_svt, f->d_sv_tot, nb), card_get(c, h_svtop, f->d_sv_top, nb);
        }
        if (max_st_out) {
            size_t nb = f_sz_bytes(f_prod(L, max_st_out, "field st"));
            card_get(c, h_std, f->d_st_d, nb), card_get(c, h_stoa, f->d_st_oa, nb), card_get(c, h_stos, f->d_st_os, nb);
            card_get(c, h_stta, f->d_st_ta, nb), card_get(c, h_stts, f->d_st_ts, nb);
        }

        size_t trace_n = f_prod(L, steps, "field trace");
        size_t *t_sym = nought(trace_n, sizeof *t_sym);
        size_t *t_port = nought(trace_n, sizeof *t_port);
        size_t *t_said = nought(trace_n, sizeof *t_said);
        size_t *t_flow = nought(trace_n, sizeof *t_flow);
        size_t *t_lo = nought(trace_n, sizeof *t_lo);
        size_t *t_arc = nought(trace_n, sizeof *t_arc);
        size_t *t_most = nought(trace_n, sizeof *t_most);
        card_get(c, t_sym, f->d_trace_sym, f_sz_bytes(trace_n));
        card_get(c, t_port, f->d_trace_port, f_sz_bytes(trace_n));
        card_get(c, t_said, f->d_trace_said, f_sz_bytes(trace_n));
        card_get(c, t_flow, f->d_trace_flow, f_sz_bytes(trace_n));
        card_get(c, t_lo, f->d_trace_lo, f_sz_bytes(trace_n));
        card_get(c, t_arc, f->d_trace_arc, f_sz_bytes(trace_n));
        card_get(c, t_most, f->d_trace_most, f_sz_bytes(trace_n));

        size_t base_epoch = f->step_epoch;
        f->step_epoch = f_sum(f->step_epoch, steps, "field step epoch");

        /* Process post-step host state and episode/commit allocation in canonical ascending logical_id order,
         * guaranteeing bit-identical episode IDs and pending commits regardless of physical lane ordering. */
        size_t *order = canonical_fiber_order(f);
        for (size_t oi = 0; oi < L; oi++) {
            size_t i = order[oi];
            Fiber *fb = &f->fibers[i];
            fb->remainder = h_rem[i];
            fb->root_cursor = h_rcur[i];
            fb->spill_len = h_splen[i];
            fb->spill = room_for(fb->spill, &fb->spill_cap, fb->spill_len ? fb->spill_len : 1, sizeof *fb->spill);
            for (size_t k = 0; k < fb->spill_len; k++) fb->spill[k] = h_spill[k * L + i];
            fb->act_len = h_alen[i];
            fb->act = room_for(fb->act, &fb->act_cap, fb->act_len ? fb->act_len : 1, sizeof *fb->act);
            for (size_t k = 0; k < fb->act_len; k++) fb->act[k] = h_act[k * L + i];
            fb->prev_len = h_plen[i];
            fb->prev = room_for(fb->prev, &fb->prev_cap, fb->prev_len ? fb->prev_len : 1, sizeof *fb->prev);
            for (size_t k = 0; k < fb->prev_len; k++) fb->prev[k] = h_prev[k * L + i];
            fb->n_se = h_nse[i];
            fb->se = room_for(fb->se, &fb->se_cap, fb->n_se ? fb->n_se : 1, sizeof *fb->se);
            for (size_t k = 0; k < fb->n_se; k++) {
                size_t at = k * L + i;
                fb->se[k] = (FiberSpendE){h_sev[at], h_see[at], h_sed[at]};
            }
            fb->n_sv = h_nsv[i];
            fb->sv = room_for(fb->sv, &fb->sv_cap, fb->n_sv ? fb->n_sv : 1, sizeof *fb->sv);
            for (size_t k = 0; k < fb->n_sv; k++) {
                size_t at = k * L + i;
                fb->sv[k] = (FiberSpendV){h_svv[at], h_svt[at], h_svtop[at]};
            }
            fb->n_st = h_nst[i];
            fb->st = room_for(fb->st, &fb->st_cap, fb->n_st ? fb->n_st : 1, sizeof *fb->st);
            for (size_t k = 0; k < fb->n_st; k++) {
                size_t at = k * L + i;
                fb->st[k] = (FiberSpendT){h_std[at], h_stoa[at], h_stos[at], h_stta[at], h_stts[at]};
            }

            size_t last = (steps - 1) * L + i;
            fb->out_sym = t_sym[last];
            fb->out_port = t_port[last];
            fb->out_said = t_said[last];
            fb->out_flow = t_flow[last];
            fb->out_lo = t_lo[last];
            fb->out_arc = t_arc[last];
            fb->out_most = t_most[last];

            if (fb->mode == FIBER_OBSERVE) {
                fb->active_episode = NONE;
                for (size_t s = 0; s < steps; s++)
                    commit_push(f, fb->logical_id, fb->commit_place, base_epoch + s, 0, 0, t_sym[s * L + i], 0);
            } else if (fb->mode == FIBER_PROPOSE) {
                size_t eidx = episode_ensure(f, fb, base_epoch);
                for (size_t s = 0; s < steps; s++) {
                    size_t at = s * L + i;
                    episode_record(&f->episodes[eidx], t_sym[at], t_flow[at], t_arc[at], t_most[at]);
                }
            } else {
                fb->active_episode = NONE;
            }
            fb->local_clock = f_sum(fb->local_clock, steps, "fiber local clock");
        }
        free(order);

        free(t_sym), free(t_port), free(t_said), free(t_flow), free(t_lo), free(t_arc), free(t_most);
        free(h_mode), free(h_csym), free(h_rem), free(h_rcur), free(h_spill), free(h_splen);
        free(h_act), free(h_alen), free(h_prev), free(h_plen);
        free(h_sev), free(h_see), free(h_sed), free(h_nse);
        free(h_svv), free(h_svt), free(h_svtop), free(h_nsv);
        free(h_std), free(h_stoa), free(h_stos), free(h_stta), free(h_stts), free(h_nst), free(h_ovf);
        break;
    }
}

void field_step(Field *f) { field_step_many(f, 1); }

void field_attach_laid(Field *f, const Simplex *s) {
    if (!s->laid.card) refuse("field_attach_laid requires a simplex laid on card");
    size_t next_gen = f->snap.generation + 1;
    snap_release_card(f);
    snap_free_host(&f->snap);
    FieldSnap *sn = &f->snap;
    memset(sn, 0, sizeof *sn);
    sn->generation = next_gen;
    sn->wave = s->wave;
    sn->ground = s->ground;
    sn->n_ports = s->n_ports;
    sn->port_of_len = s->port_of_len;
    sn->n_v = s->n_v;
    sn->root_len = s->n_places;
    sn->deep_most = s->deep_most;
    sn->plain = s->plain;
    sn->resolved = s->resolved;
    sn->ground_ordered = !s->ground_unordered;
    sn->port_sym = nought(sn->n_ports ? sn->n_ports : 1, sizeof *sn->port_sym);
    sn->port_v = nought(sn->n_ports ? sn->n_ports : 1, sizeof *sn->port_v);
    if (sn->n_ports) {
        memcpy(sn->port_sym, s->port_sym, f_sz_bytes(sn->n_ports));
        memcpy(sn->port_v, s->port_v, f_sz_bytes(sn->n_ports));
    }
    sn->port_of = nought(sn->port_of_len ? sn->port_of_len : 1, sizeof *sn->port_of);
    if (sn->port_of_len) memcpy(sn->port_of, s->port_of, f_sz_bytes(sn->port_of_len));
    sn->root_places = nought(sn->root_len ? sn->root_len : 1, sizeof *sn->root_places);
    if (sn->root_len) memcpy(sn->root_places, s->places, f_w_bytes(sn->root_len));
    for (size_t i = 0; i < f->n_episodes; i++) {
        if (f->episodes[i].state == EP_OPEN && f->episodes[i].snap_gen != next_gen) {
            f->episodes[i].state = EP_EXPIRED;
            f->episodes[i].verdict = VERDICT_EXPIRED;
            f->expired_episodes++;
        }
    }
    for (size_t i = 0; i < f->n_proposal_sets; i++)
        if (f->proposal_sets[i].state == PSET_OPEN && f->proposal_sets[i].snap_gen != next_gen)
            f->proposal_sets[i].state = PSET_EXPIRED;
    for (size_t i = 0; i < f->n_fibers; i++) {
        f->fibers[i].active_episode = NONE;
        f->fibers[i].n_se = f->fibers[i].n_sv = f->fibers[i].n_st = 0;
    }
}

static size_t laid_on_circle(size_t wave, size_t run, size_t total, size_t shift) {
    size_t a = run >> shift, b = total >> shift;
    return a == b ? wave : f_prod(a, wave, "laid circle") / b;
}

static void laid_pick_ext_drive(const size_t *ed, size_t np, size_t wave, size_t rem,
                                size_t root_cur, size_t spill_len, size_t *y_out,
                                size_t *lo_out, size_t *arc_out, size_t *d_out,
                                size_t *most_out, bool *narrow_out) {
    size_t half = SPAN_PLACES >> 1;
    size_t total_d = 0, most_p = 0, most_d = 0;
    for (size_t p = 0; p < np; p++) {
        size_t d = ed[p];
        total_d = f_sum(total_d, d, "laid ext total");
        if (!p || d > most_d) most_p = p, most_d = d;
    }
    *most_out = most_d;
    if (!total_d) {
        *y_out = 0, *lo_out = 0, *arc_out = 0, *d_out = 0, *narrow_out = false;
        return;
    }
    size_t shift = 0;
    while (total_d >> shift > wave) shift++;
    if (!(rem >> half) && !spill_len && !root_cur) {
        size_t run = 0;
        for (size_t p = 0; p < most_p; p++) run += ed[p];
        size_t lo = laid_on_circle(wave, run, total_d, shift);
        size_t hi = laid_on_circle(wave, run + ed[most_p], total_d, shift);
        *y_out = most_p, *lo_out = lo, *arc_out = hi - lo, *d_out = ed[most_p], *narrow_out = false;
        return;
    }
    size_t run = 0, lo = 0, hi = 0, y = 0, r = rem & (wave - 1);
    for (y = 0; y < np; y++) {
        run += ed[y];
        hi = laid_on_circle(wave, run, total_d, shift);
        if (r < hi) break;
        lo = hi;
    }
    if (y >= np) y = np - 1;
    *y_out = y, *lo_out = lo, *arc_out = hi - lo, *d_out = ed[y], *narrow_out = true;
}

void field_step_laid(Field *f, Simplex *s) {
    if (!s->laid.card) refuse("field_step_laid requires a simplex laid on card");
    size_t L = f->n_fibers;
    if (!L) return;
    size_t half = SPAN_PLACES >> 1;
    size_t stride = 1 + 1;
    for (size_t i = 0; i < L; i++) {
        size_t need = f->fibers[i].act_len + 1 + 1;
        if (need > stride) stride = need;
    }
    size_t *act = nought(f_prod(L, stride, "laid field act"), sizeof *act);
    size_t *meta = nought(L << 1 << 1, sizeof *meta);
    size_t *out = nought(f_prod(L, (1 << 1 << 1) + 1, "laid field out"), sizeof *out);
    bool *has_ext = nought(L, sizeof *has_ext);
    bool *ext_narrow = nought(L, sizeof *ext_narrow);
    size_t *ext_y = nought(L, sizeof *ext_y);
    size_t *ext_lo = nought(L, sizeof *ext_lo);
    size_t *ext_arc = nought(L, sizeof *ext_arc);
    size_t *ext_d = nought(L, sizeof *ext_d);
    size_t *ext_most = nought(L, sizeof *ext_most);
    for (size_t i = 0; i < L; i++) {
        Fiber *fb = &f->fibers[i];
        size_t na = fb->act_len < stride ? fb->act_len : stride;
        if (na) memcpy(act + i * stride, fb->act, na * sizeof *act);
        size_t clamped = NONE;
        if (fb->mode == FIBER_OBSERVE || fb->mode == FIBER_PROBE) {
            clamped = fb->clamped_sym < s->port_of_len ? s->port_of[fb->clamped_sym] : NONE;
            if (clamped == NONE) clamped = s->n_ports;
        } else if (s->n_ports && fb->ext_drive && fb->ext_drive_len == s->n_ports) {
            has_ext[i] = true;
            laid_pick_ext_drive(fb->ext_drive, s->n_ports, s->wave, fb->remainder,
                                fb->root_cursor, fb->spill_len,
                                &ext_y[i], &ext_lo[i], &ext_arc[i], &ext_d[i], &ext_most[i], &ext_narrow[i]);
            clamped = ext_y[i];
        }
        size_t *m = meta + (i << 1 << 1);
        m[0] = na;
        m[1] = clamped;
        m[1 + 1] = fb->remainder;
        m[1 + 1 + 1] = 1;
    }
    simplex_laid_probe(s, L, stride, act, meta, out);
    size_t base_epoch = f->step_epoch;
    f->step_epoch = f_sum(f->step_epoch, 1, "field step epoch");
    size_t *order = canonical_fiber_order(f);
    for (size_t oi = 0; oi < L; oi++) {
        size_t i = order[oi];
        Fiber *fb = &f->fibers[i];
        const size_t *o = out + i * ((1 << 1 << 1) + 1);
        size_t y = o[0], fy = o[1], lo = o[1 + 1], best = o[1 + 1 + 1], most = o[1 << 1 << 1];
        size_t arc = fy;
        size_t na_new = meta[i << 1 << 1];
        fb->prev_len = fb->act_len;
        fb->prev = room_for(fb->prev, &fb->prev_cap, fb->prev_len ? fb->prev_len : 1, sizeof *fb->prev);
        if (fb->prev_len) memcpy(fb->prev, fb->act, fb->prev_len * sizeof *fb->prev);
        fb->act_len = na_new;
        fb->act = room_for(fb->act, &fb->act_cap, na_new ? na_new : 1, sizeof *fb->act);
        if (na_new) memcpy(fb->act, act + i * stride, na_new * sizeof *fb->act);
        if (has_ext[i]) {
            y = ext_y[i], fy = ext_d[i], lo = ext_lo[i], arc = ext_arc[i], most = ext_most[i];
            size_t sym_out = y < s->n_ports ? s->port_sym[y] : NONE;
            fb->out_port = y < s->n_ports ? y : NONE;
            fb->out_sym = sym_out;
            fb->out_said = sym_out;
            fb->out_flow = fy, fb->out_lo = lo, fb->out_arc = arc, fb->out_most = most;
            if (ext_narrow[i] && arc) {
                size_t r = fb->remainder & (s->wave - 1);
                size_t off = r >= lo ? r - lo : 0;
                fb->remainder = f_sum(f_prod(arc, fb->remainder >> half, "laid ext rem narrow"), off, "laid ext rem");
                while (!(fb->remainder >> half)) {
                    if (fb->spill_len) {
                        fb->remainder = (fb->remainder << half) | fb->spill[--fb->spill_len];
                    } else if (fb->root_cursor) {
                        fb->remainder = (fb->remainder << half) | f->snap.root_places[--fb->root_cursor];
                    } else break;
                }
            }
            if (fb->mode == FIBER_PROPOSE) {
                size_t eidx = episode_ensure(f, fb, base_epoch);
                episode_record(&f->episodes[eidx], sym_out, fy, arc, most);
            } else {
                fb->active_episode = NONE;
            }
            fb->local_clock = f_sum(fb->local_clock, 1, "fiber local clock");
            continue;
        }
        size_t sym_out = (y != NONE && y < s->n_ports) ? s->port_sym[y] :
                         ((fb->mode == FIBER_OBSERVE || fb->mode == FIBER_PROBE) ? fb->clamped_sym : NONE);
        fb->out_port = y < s->n_ports ? y : NONE;
        fb->out_sym = sym_out;
        fb->out_said = (best != NONE && best < s->n_ports) ? s->port_sym[best] : NONE;
        fb->out_flow = fy, fb->out_lo = lo, fb->out_arc = arc, fb->out_most = most;
        /* Update carried remainder identically to simplex_pick / simplex_take on unified single-law flow. */
        if (fb->mode == FIBER_NAVIGATE || fb->mode == FIBER_PROPOSE) {
            if ((fb->remainder >> half) && fy) {
                size_t r = fb->remainder & (s->wave - 1);
                size_t hi = lo + fy;
                size_t off = r >= lo && r < hi ? r - lo : 0;
                fb->remainder = f_sum(f_prod(fy, fb->remainder >> half, "laid rem narrow"), off, "laid rem");
                while (!(fb->remainder >> half)) {
                    if (fb->spill_len) {
                        fb->remainder = (fb->remainder << half) | fb->spill[--fb->spill_len];
                    } else if (fb->root_cursor) {
                        fb->remainder = (fb->remainder << half) | f->snap.root_places[--fb->root_cursor];
                    } else break;
                }
            }
        } else if (fy) {
            if (fb->remainder >> half >= fy) {
                fb->spill = room_for(fb->spill, &fb->spill_cap, fb->spill_len + 1, sizeof *fb->spill);
                fb->spill[fb->spill_len++] = (word)(fb->remainder & (s->wave - 1));
                fb->remainder >>= half;
            }
            fb->remainder = f_sum(f_prod(fb->remainder / fy, s->wave, "laid rem wide"), lo + fb->remainder % fy, "laid rem");
        }
        if (fb->mode == FIBER_OBSERVE) {
            fb->active_episode = NONE;
            commit_push(f, fb->logical_id, fb->commit_place, base_epoch, 0, 0, sym_out, 0);
        } else if (fb->mode == FIBER_PROPOSE) {
            size_t eidx = episode_ensure(f, fb, base_epoch);
            episode_record(&f->episodes[eidx], sym_out, fy, arc, most);
        } else {
            fb->active_episode = NONE;
        }
        fb->local_clock = f_sum(fb->local_clock, 1, "fiber local clock");
    }
    free(order), free(act), free(meta), free(out);
    free(has_ext), free(ext_narrow), free(ext_y), free(ext_lo), free(ext_arc), free(ext_d), free(ext_most);
}

/* ---- canonical logical-ID external commit -------------------------------------------------------------------------------- */

static bool commit_before(const FieldCommit *a, const FieldCommit *b) {
    if (a->step_seq != b->step_seq) return a->step_seq < b->step_seq;
    if (a->logical_id != b->logical_id) return a->logical_id < b->logical_id;
    if (a->episode_id != b->episode_id) return a->episode_id < b->episode_id;
    return a->sub_seq < b->sub_seq;
}

static void commit_sort(FieldCommit *a, FieldCommit *tmp, size_t n) {
    if (n <= 1) return;
    size_t mid = n >> 1;
    commit_sort(a, tmp, mid);
    commit_sort(a + mid, tmp + mid, n - mid);
    size_t i = 0, j = mid, k = 0;
    while (i < mid && j < n) tmp[k++] = commit_before(&a[i], &a[j]) ? a[i++] : a[j++];
    while (i < mid) tmp[k++] = a[i++];
    while (j < n) tmp[k++] = a[j++];
    memcpy(a, tmp, n * sizeof *a);
}

size_t field_commit_with(Field *f, FieldCommitSink sink, void *ctx) {
    if (!f || !f->n_pending) return 0;
    /* Drop any stale-snapshot pending commits before evaluating the active causal frontier. */
    size_t live = 0;
    for (size_t i = 0; i < f->n_pending; i++)
        if (f->pending[i].snap_gen == f->snap.generation) f->pending[live++] = f->pending[i];
    f->n_pending = live;
    if (!live) return 0;
    /* Global causal frontier drain barrier: never drain a pending commit at or past the
     * opening epoch of any still-open proposal set on the active snapshot, so split-drain
     * and whole-drain commits produce bit-identical states under arbitrary close order. */
    size_t frontier = NONE;
    for (size_t i = 0; i < f->n_proposal_sets; i++) {
        const FieldProposalSet *ps = &f->proposal_sets[i];
        if (ps->state == PSET_OPEN && ps->snap_gen == f->snap.generation &&
            (frontier == NONE || ps->opening_epoch < frontier))
            frontier = ps->opening_epoch;
    }
    if (frontier == 0) return 0;
    FieldCommit *tmp = nought(f->n_pending, sizeof *tmp);
    commit_sort(f->pending, tmp, f->n_pending);
    free(tmp);
    size_t n = f->n_pending, drain = 0;
    while (drain < n && (frontier == NONE || f->pending[drain].step_seq < frontier)) drain++;
    if (!drain) return 0;
    for (size_t i = 0; i < drain; i++) {
        const FieldCommit *c = &f->pending[i];
        if (sink) sink(ctx, c);
        if (c->episode_id) {
            for (size_t j = 0; j < f->n_episodes; j++) {
                if (f->episodes[j].episode_id == c->episode_id) {
                    f->episodes[j].committed = true;
                    break;
                }
            }
        }
        if (c->proposal_set_id) {
            FieldProposalSet *ps = proposal_set_find(f, c->proposal_set_id);
            if (ps) ps->drained = true;
        }
    }
    if (drain < n) memmove(f->pending, f->pending + drain, f_prod(n - drain, sizeof *f->pending, "pending shift"));
    f->n_pending = n - drain;
    return drain;
}

static void commit_simplex_sink(void *ctx, const FieldCommit *c) {
    Simplex *s = ctx;
    if (c->commit_place != s->here) simplex_enter(s, c->commit_place);
    (void)simplex_step(s, c->sym);
}

static void commit_laid_sink(void *ctx, const FieldCommit *c) {
    Simplex *s = ctx;
    Heard out = {0};
    size_t pl = c->commit_place, sym = c->sym;
    simplex_moment(s, 1, &pl, &sym, &out);
}

size_t field_commit(Field *f, Simplex *s) { return field_commit_with(f, commit_simplex_sink, s); }

size_t field_commit_laid(Field *f, Simplex *s) {
    if (!s->laid.card) return field_commit(f, s);
    return field_commit_with(f, commit_laid_sink, s);
}

/* ---- snapshot-before-seal persistence (canonical logical-ID order) ------------------------------------------------------- */

static void wr_bytes(FILE *fp, const void *p, size_t n) {
    if (n && fwrite(p, 1, n, fp) != n) refuse("field save write");
}

static void rd_bytes(FILE *fp, void *p, size_t n) {
    if (n && fread(p, 1, n, fp) != n) refuse("field load read");
}

static void wr_sz(FILE *fp, size_t v) { wr_bytes(fp, &v, sizeof v); }

static size_t rd_sz_file(FILE *fp) {
    size_t v = 0;
    rd_bytes(fp, &v, sizeof v);
    return v;
}

void field_save(const Field *f, void *file) {
    FILE *fp = file;
    const FieldSnap *sn = &f->snap;
    wr_sz(fp, sn->wave), wr_sz(fp, sn->ground), wr_sz(fp, sn->n_ports), wr_sz(fp, sn->port_of_len);
    wr_sz(fp, sn->n_v), wr_sz(fp, sn->n_ex), wr_sz(fp, sn->n_fx);
    wr_sz(fp, sn->tally_len), wr_sz(fp, sn->tube_len), wr_sz(fp, sn->tube_cells), wr_sz(fp, sn->root_len);
    wr_sz(fp, sn->deep_most), wr_sz(fp, sn->generation);
    wr_sz(fp, sn->banded), wr_sz(fp, sn->band_first), wr_sz(fp, sn->ground_len);
    wr_sz(fp, sn->plain ? 1 : 0), wr_sz(fp, sn->resolved ? 1 : 0), wr_sz(fp, sn->ground_ordered ? 1 : 0);
    wr_sz(fp, f->force_sparse ? 1 : 0);
    wr_bytes(fp, sn->v_depth, f_sz_bytes(sn->n_v));
    wr_bytes(fp, sn->v_n, f_sz_bytes(sn->n_v));
    wr_bytes(fp, sn->v_edges, f_sz_bytes(sn->n_v));
    wr_bytes(fp, sn->v_edge_len, f_sz_bytes(sn->n_v));
    wr_bytes(fp, sn->v_faces, f_sz_bytes(sn->n_v));
    wr_bytes(fp, sn->v_face_len, f_sz_bytes(sn->n_v));
    wr_bytes(fp, sn->v_top, f_sz_bytes(sn->n_v));
    wr_bytes(fp, sn->v_last, f_sz_bytes(sn->n_v));
    wr_bytes(fp, sn->e_port, f_sz_bytes(sn->n_ex));
    wr_bytes(fp, sn->e_count, f_sz_bytes(sn->n_ex));
    wr_bytes(fp, sn->f_child, f_sz_bytes(sn->n_fx));
    wr_bytes(fp, sn->f_port, f_sz_bytes(sn->n_fx));
    wr_bytes(fp, sn->tally_once, f_sz_bytes(sn->tally_len));
    wr_bytes(fp, sn->tally_twice, f_sz_bytes(sn->tally_len));
    wr_bytes(fp, sn->tube_carried, f_sz_bytes(sn->tube_cells));
    wr_bytes(fp, sn->tube_missed, f_sz_bytes(sn->tube_cells));
    wr_bytes(fp, sn->tube_row_off, f_sz_bytes(sn->tube_len));
    wr_bytes(fp, sn->tube_row_len, f_sz_bytes(sn->tube_len));
    wr_bytes(fp, sn->port_sym, f_sz_bytes(sn->n_ports));
    wr_bytes(fp, sn->port_v, f_sz_bytes(sn->n_ports));
    wr_bytes(fp, sn->port_of, f_sz_bytes(sn->port_of_len));
    wr_bytes(fp, sn->ground_sums, f_sz_bytes(sn->ground_len));
    wr_bytes(fp, sn->root_places, f_w_bytes(sn->root_len));

    wr_sz(fp, f->next_episode_id), wr_sz(fp, f->next_proposal_set_id), wr_sz(fp, f->next_mail_seq), wr_sz(fp, f->step_epoch);
    wr_sz(fp, f->accepted_episodes), wr_sz(fp, f->rejected_episodes), wr_sz(fp, f->expired_episodes);

    wr_sz(fp, f->n_proposal_sets);
    for (size_t i = 0; i < f->n_proposal_sets; i++) {
        const FieldProposalSet *ps = &f->proposal_sets[i];
        wr_sz(fp, ps->set_id), wr_sz(fp, ps->snap_gen), wr_sz(fp, ps->commit_place), wr_sz(fp, ps->opening_epoch);
        wr_sz(fp, ps->winner_episode_id), wr_sz(fp, ps->authority_id);
        wr_sz(fp, (size_t)ps->state), wr_sz(fp, ps->drained ? 1 : 0);
    }

    /* Serialize fibers in canonical ascending logical_id order, independent of physical lane permutation. */
    wr_sz(fp, f->n_fibers);
    size_t *order = canonical_fiber_order(f);
    for (size_t oi = 0; oi < f->n_fibers; oi++) {
        const Fiber *fb = &f->fibers[order[oi]];
        wr_sz(fp, fb->logical_id), wr_sz(fp, fb->generation), wr_sz(fp, fb->commit_place), wr_sz(fp, fb->local_clock), wr_sz(fp, fb->mail_seq);
        wr_sz(fp, (size_t)fb->mode), wr_sz(fp, fb->clamped_sym), wr_sz(fp, fb->proposal_set_id);
        wr_sz(fp, fb->act_len), wr_bytes(fp, fb->act, f_sz_bytes(fb->act_len));
        wr_sz(fp, fb->prev_len), wr_bytes(fp, fb->prev, f_sz_bytes(fb->prev_len));
        wr_sz(fp, fb->remainder), wr_sz(fp, fb->root_cursor);
        wr_sz(fp, fb->spill_len), wr_bytes(fp, fb->spill, f_w_bytes(fb->spill_len));
        wr_sz(fp, fb->ext_drive_len), wr_bytes(fp, fb->ext_drive, f_sz_bytes(fb->ext_drive_len));
        wr_sz(fp, fb->n_sv), wr_bytes(fp, fb->sv, f_prod(fb->n_sv, sizeof *fb->sv, "sv"));
        wr_sz(fp, fb->n_se), wr_bytes(fp, fb->se, f_prod(fb->n_se, sizeof *fb->se, "se"));
        wr_sz(fp, fb->n_st), wr_bytes(fp, fb->st, f_prod(fb->n_st, sizeof *fb->st, "st"));
        wr_sz(fp, fb->n_open), wr_bytes(fp, fb->openings, f_prod(fb->n_open, sizeof *fb->openings, "open"));
        wr_sz(fp, fb->active_episode);
        wr_sz(fp, fb->n_inbox), wr_bytes(fp, fb->inbox, f_prod(fb->n_inbox, sizeof *fb->inbox, "inbox"));
        wr_sz(fp, fb->out_sym), wr_sz(fp, fb->out_port), wr_sz(fp, fb->out_said);
        wr_sz(fp, fb->out_flow), wr_sz(fp, fb->out_lo), wr_sz(fp, fb->out_arc), wr_sz(fp, fb->out_most);
        wr_sz(fp, fb->accepted_count), wr_sz(fp, fb->rejected_count), wr_sz(fp, fb->expired_count);
    }
    free(order);

    wr_sz(fp, f->n_episodes);
    for (size_t i = 0; i < f->n_episodes; i++) {
        const FiberEpisode *ep = &f->episodes[i];
        wr_sz(fp, ep->origin_id), wr_sz(fp, ep->origin_gen), wr_sz(fp, ep->snap_gen);
        wr_sz(fp, ep->episode_id), wr_sz(fp, ep->seq_id), wr_sz(fp, ep->authority_id), wr_sz(fp, ep->proposal_set_id);
        wr_sz(fp, ep->commit_place), wr_sz(fp, ep->opening_clock), wr_sz(fp, ep->opening_epoch);
        wr_sz(fp, ep->elapsed_ticks), wr_sz(fp, ep->pre_wave);
        wr_sz(fp, (size_t)ep->state), wr_sz(fp, (size_t)ep->verdict), wr_sz(fp, ep->committed ? 1 : 0);
        wr_sz(fp, ep->n_syms);
        wr_bytes(fp, ep->syms, f_sz_bytes(ep->n_syms));
        wr_bytes(fp, ep->pre_flow, f_sz_bytes(ep->n_syms));
        wr_bytes(fp, ep->pre_arc, f_sz_bytes(ep->n_syms));
        wr_bytes(fp, ep->pre_most, f_sz_bytes(ep->n_syms));
    }

    wr_sz(fp, f->n_outbox);
    if (f->n_outbox) {
        FiberMail *ob = nought(f->n_outbox, sizeof *ob);
        FiberMail *tmp = nought(f->n_outbox, sizeof *tmp);
        memcpy(ob, f->outbox, f_prod(f->n_outbox, sizeof *ob, "outbox"));
        mail_sort(ob, tmp, f->n_outbox);
        wr_bytes(fp, ob, f_prod(f->n_outbox, sizeof *ob, "outbox"));
        free(tmp), free(ob);
    }
    wr_sz(fp, f->n_pending);
    if (f->n_pending) {
        FieldCommit *pd = nought(f->n_pending, sizeof *pd);
        FieldCommit *tmp = nought(f->n_pending, sizeof *tmp);
        memcpy(pd, f->pending, f_prod(f->n_pending, sizeof *pd, "pending"));
        commit_sort(pd, tmp, f->n_pending);
        wr_bytes(fp, pd, f_prod(f->n_pending, sizeof *pd, "pending"));
        free(tmp), free(pd);
    }
}

void field_load(Field *f, void *file) {
    FILE *fp = file;
    Card *saved_card = f->card;
    field_free(f);
    field_init(f, saved_card);

    FieldSnap *sn = &f->snap;
    sn->wave = rd_sz_file(fp), sn->ground = rd_sz_file(fp), sn->n_ports = rd_sz_file(fp), sn->port_of_len = rd_sz_file(fp);
    sn->n_v = rd_sz_file(fp), sn->n_ex = rd_sz_file(fp), sn->n_fx = rd_sz_file(fp);
    sn->tally_len = rd_sz_file(fp), sn->tube_len = rd_sz_file(fp), sn->tube_cells = rd_sz_file(fp), sn->root_len = rd_sz_file(fp);
    sn->deep_most = rd_sz_file(fp), sn->generation = rd_sz_file(fp);
    sn->banded = rd_sz_file(fp), sn->band_first = rd_sz_file(fp), sn->ground_len = rd_sz_file(fp);
    sn->plain = rd_sz_file(fp) != 0, sn->resolved = rd_sz_file(fp) != 0, sn->ground_ordered = rd_sz_file(fp) != 0;
    f->force_sparse = rd_sz_file(fp) != 0;

    sn->v_depth = nought(sn->n_v ? sn->n_v : 1, sizeof *sn->v_depth);
    sn->v_n = nought(sn->n_v ? sn->n_v : 1, sizeof *sn->v_n);
    sn->v_edges = nought(sn->n_v ? sn->n_v : 1, sizeof *sn->v_edges);
    sn->v_edge_len = nought(sn->n_v ? sn->n_v : 1, sizeof *sn->v_edge_len);
    sn->v_faces = nought(sn->n_v ? sn->n_v : 1, sizeof *sn->v_faces);
    sn->v_face_len = nought(sn->n_v ? sn->n_v : 1, sizeof *sn->v_face_len);
    sn->v_top = nought(sn->n_v ? sn->n_v : 1, sizeof *sn->v_top);
    sn->v_last = nought(sn->n_v ? sn->n_v : 1, sizeof *sn->v_last);
    rd_bytes(fp, sn->v_depth, f_sz_bytes(sn->n_v));
    rd_bytes(fp, sn->v_n, f_sz_bytes(sn->n_v));
    rd_bytes(fp, sn->v_edges, f_sz_bytes(sn->n_v));
    rd_bytes(fp, sn->v_edge_len, f_sz_bytes(sn->n_v));
    rd_bytes(fp, sn->v_faces, f_sz_bytes(sn->n_v));
    rd_bytes(fp, sn->v_face_len, f_sz_bytes(sn->n_v));
    rd_bytes(fp, sn->v_top, f_sz_bytes(sn->n_v));
    rd_bytes(fp, sn->v_last, f_sz_bytes(sn->n_v));

    sn->e_port = nought(sn->n_ex ? sn->n_ex : 1, sizeof *sn->e_port);
    sn->e_count = nought(sn->n_ex ? sn->n_ex : 1, sizeof *sn->e_count);
    rd_bytes(fp, sn->e_port, f_sz_bytes(sn->n_ex));
    rd_bytes(fp, sn->e_count, f_sz_bytes(sn->n_ex));

    sn->f_child = nought(sn->n_fx ? sn->n_fx : 1, sizeof *sn->f_child);
    sn->f_port = nought(sn->n_fx ? sn->n_fx : 1, sizeof *sn->f_port);
    rd_bytes(fp, sn->f_child, f_sz_bytes(sn->n_fx));
    rd_bytes(fp, sn->f_port, f_sz_bytes(sn->n_fx));

    sn->tally_once = nought(sn->tally_len ? sn->tally_len : 1, sizeof *sn->tally_once);
    sn->tally_twice = nought(sn->tally_len ? sn->tally_len : 1, sizeof *sn->tally_twice);
    rd_bytes(fp, sn->tally_once, f_sz_bytes(sn->tally_len));
    rd_bytes(fp, sn->tally_twice, f_sz_bytes(sn->tally_len));

    sn->tube_carried = nought(sn->tube_cells ? sn->tube_cells : 1, sizeof *sn->tube_carried);
    sn->tube_missed = nought(sn->tube_cells ? sn->tube_cells : 1, sizeof *sn->tube_missed);
    sn->tube_row_off = nought(sn->tube_len ? sn->tube_len : 1, sizeof *sn->tube_row_off);
    sn->tube_row_len = nought(sn->tube_len ? sn->tube_len : 1, sizeof *sn->tube_row_len);
    rd_bytes(fp, sn->tube_carried, f_sz_bytes(sn->tube_cells));
    rd_bytes(fp, sn->tube_missed, f_sz_bytes(sn->tube_cells));
    rd_bytes(fp, sn->tube_row_off, f_sz_bytes(sn->tube_len));
    rd_bytes(fp, sn->tube_row_len, f_sz_bytes(sn->tube_len));

    sn->port_sym = nought(sn->n_ports ? sn->n_ports : 1, sizeof *sn->port_sym);
    sn->port_v = nought(sn->n_ports ? sn->n_ports : 1, sizeof *sn->port_v);
    sn->port_of = nought(sn->port_of_len ? sn->port_of_len : 1, sizeof *sn->port_of);
    sn->ground_sums = nought(sn->ground_len ? sn->ground_len : 1, sizeof *sn->ground_sums);
    sn->root_places = nought(sn->root_len ? sn->root_len : 1, sizeof *sn->root_places);
    rd_bytes(fp, sn->port_sym, f_sz_bytes(sn->n_ports));
    rd_bytes(fp, sn->port_v, f_sz_bytes(sn->n_ports));
    rd_bytes(fp, sn->port_of, f_sz_bytes(sn->port_of_len));
    rd_bytes(fp, sn->ground_sums, f_sz_bytes(sn->ground_len));
    rd_bytes(fp, sn->root_places, f_w_bytes(sn->root_len));
    snap_build_ground_index(sn);
    snap_upload(f);

    f->next_episode_id = rd_sz_file(fp), f->next_proposal_set_id = rd_sz_file(fp), f->next_mail_seq = rd_sz_file(fp), f->step_epoch = rd_sz_file(fp);
    f->accepted_episodes = rd_sz_file(fp), f->rejected_episodes = rd_sz_file(fp), f->expired_episodes = rd_sz_file(fp);

    f->n_proposal_sets = rd_sz_file(fp);
    f->pset_cap = f->n_proposal_sets + 1;
    f->proposal_sets = nought(f->pset_cap, sizeof *f->proposal_sets);
    for (size_t i = 0; i < f->n_proposal_sets; i++) {
        FieldProposalSet *ps = &f->proposal_sets[i];
        ps->set_id = rd_sz_file(fp), ps->snap_gen = rd_sz_file(fp), ps->commit_place = rd_sz_file(fp), ps->opening_epoch = rd_sz_file(fp);
        ps->winner_episode_id = rd_sz_file(fp), ps->authority_id = rd_sz_file(fp);
        ps->state = (ProposalSetState)rd_sz_file(fp), ps->drained = rd_sz_file(fp) != 0;
    }

    f->n_fibers = rd_sz_file(fp);
    f->fiber_cap = f->n_fibers + 1;
    f->fibers = nought(f->fiber_cap, sizeof *f->fibers);
    for (size_t i = 0; i < f->n_fibers; i++) {
        Fiber *fb = &f->fibers[i];
        fb->logical_id = rd_sz_file(fp), fb->generation = rd_sz_file(fp);
        fb->commit_place = rd_sz_file(fp), fb->local_clock = rd_sz_file(fp), fb->mail_seq = rd_sz_file(fp);
        fb->mode = (FiberMode)rd_sz_file(fp), fb->clamped_sym = rd_sz_file(fp), fb->proposal_set_id = rd_sz_file(fp);
        fb->act_len = rd_sz_file(fp), fb->act_cap = fb->act_len + 1;
        fb->act = nought(fb->act_cap, sizeof *fb->act), rd_bytes(fp, fb->act, f_sz_bytes(fb->act_len));
        fb->prev_len = rd_sz_file(fp), fb->prev_cap = fb->prev_len + 1;
        fb->prev = nought(fb->prev_cap, sizeof *fb->prev), rd_bytes(fp, fb->prev, f_sz_bytes(fb->prev_len));
        fb->remainder = rd_sz_file(fp), fb->root_cursor = rd_sz_file(fp);
        fb->spill_len = rd_sz_file(fp), fb->spill_cap = fb->spill_len + 1;
        fb->spill = nought(fb->spill_cap, sizeof *fb->spill), rd_bytes(fp, fb->spill, f_w_bytes(fb->spill_len));
        fb->ext_drive_len = rd_sz_file(fp), fb->ext_drive_cap = fb->ext_drive_len + 1;
        fb->ext_drive = nought(fb->ext_drive_cap, sizeof *fb->ext_drive), rd_bytes(fp, fb->ext_drive, f_sz_bytes(fb->ext_drive_len));
        fb->n_sv = rd_sz_file(fp), fb->sv_cap = fb->n_sv + 1;
        fb->sv = nought(fb->sv_cap, sizeof *fb->sv), rd_bytes(fp, fb->sv, f_prod(fb->n_sv, sizeof *fb->sv, "sv"));
        fb->n_se = rd_sz_file(fp), fb->se_cap = fb->n_se + 1;
        fb->se = nought(fb->se_cap, sizeof *fb->se), rd_bytes(fp, fb->se, f_prod(fb->n_se, sizeof *fb->se, "se"));
        fb->n_st = rd_sz_file(fp), fb->st_cap = fb->n_st + 1;
        fb->st = nought(fb->st_cap, sizeof *fb->st), rd_bytes(fp, fb->st, f_prod(fb->n_st, sizeof *fb->st, "st"));
        fb->n_open = rd_sz_file(fp), fb->open_cap = fb->n_open + 1;
        fb->openings = nought(fb->open_cap, sizeof *fb->openings), rd_bytes(fp, fb->openings, f_prod(fb->n_open, sizeof *fb->openings, "open"));
        fb->active_episode = rd_sz_file(fp);
        fb->n_inbox = rd_sz_file(fp), fb->inbox_cap = fb->n_inbox + 1;
        fb->inbox = nought(fb->inbox_cap, sizeof *fb->inbox), rd_bytes(fp, fb->inbox, f_prod(fb->n_inbox, sizeof *fb->inbox, "inbox"));
        fb->out_sym = rd_sz_file(fp), fb->out_port = rd_sz_file(fp), fb->out_said = rd_sz_file(fp);
        fb->out_flow = rd_sz_file(fp), fb->out_lo = rd_sz_file(fp), fb->out_arc = rd_sz_file(fp), fb->out_most = rd_sz_file(fp);
        fb->accepted_count = rd_sz_file(fp), fb->rejected_count = rd_sz_file(fp), fb->expired_count = rd_sz_file(fp);
    }

    f->n_episodes = rd_sz_file(fp);
    f->ep_cap = f->n_episodes + 1;
    f->episodes = nought(f->ep_cap, sizeof *f->episodes);
    for (size_t i = 0; i < f->n_episodes; i++) {
        FiberEpisode *ep = &f->episodes[i];
        ep->origin_id = rd_sz_file(fp), ep->origin_gen = rd_sz_file(fp), ep->snap_gen = rd_sz_file(fp);
        ep->episode_id = rd_sz_file(fp), ep->seq_id = rd_sz_file(fp), ep->authority_id = rd_sz_file(fp), ep->proposal_set_id = rd_sz_file(fp);
        ep->commit_place = rd_sz_file(fp), ep->opening_clock = rd_sz_file(fp), ep->opening_epoch = rd_sz_file(fp);
        ep->elapsed_ticks = rd_sz_file(fp), ep->pre_wave = rd_sz_file(fp);
        ep->state = (EpisodeState)rd_sz_file(fp), ep->verdict = (FiberVerdict)rd_sz_file(fp);
        ep->committed = rd_sz_file(fp) != 0;
        ep->n_syms = rd_sz_file(fp), ep->cap = ep->n_syms + 1;
        ep->syms = nought(ep->cap, sizeof *ep->syms);
        ep->pre_flow = nought(ep->cap, sizeof *ep->pre_flow);
        ep->pre_arc = nought(ep->cap, sizeof *ep->pre_arc);
        ep->pre_most = nought(ep->cap, sizeof *ep->pre_most);
        rd_bytes(fp, ep->syms, f_sz_bytes(ep->n_syms));
        rd_bytes(fp, ep->pre_flow, f_sz_bytes(ep->n_syms));
        rd_bytes(fp, ep->pre_arc, f_sz_bytes(ep->n_syms));
        rd_bytes(fp, ep->pre_most, f_sz_bytes(ep->n_syms));
    }

    f->n_outbox = rd_sz_file(fp), f->outbox_cap = f->n_outbox + 1;
    f->outbox = nought(f->outbox_cap, sizeof *f->outbox);
    rd_bytes(fp, f->outbox, f_prod(f->n_outbox, sizeof *f->outbox, "outbox"));

    f->n_pending = rd_sz_file(fp), f->pend_cap = f->n_pending + 1;
    f->pending = nought(f->pend_cap, sizeof *f->pending);
    rd_bytes(fp, f->pending, f_prod(f->n_pending, sizeof *f->pending, "pending"));
}
