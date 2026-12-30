/* carto.c: Non-averaging morphodynamic cartography (carto.h).
 * Zero floats, zero signed types, zero fixed-width types, zero bare literals > 1. */
#include "athena/carto.h"
#include "transport/transport.h"
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 CartoWide;

static inline size_t carto_milli(void) {
    size_t a = (size_t)1 << (1 + 1 + 1);
    size_t b = a << 1;
    size_t c = (size_t)1 << ((HOLD_FRACTION >> 1) + 1 + 1);
    return c - b - a;
}

static inline void acc_wave(size_t *hi, size_t *lo, size_t add, size_t wave) {
    if (!add || !wave) return;
    CartoWide s = (CartoWide)*lo + add;
    *hi += (size_t)(s / wave);
    *lo = (size_t)(s % wave);
}

static inline size_t regime_of(size_t flow, size_t wave) {
    if (flow > (wave >> 1)) return CARTO_LAMINAR;
    if (flow > (wave >> (1 + 1 + 1 + 1))) return CARTO_STRUCTURAL;
    return CARTO_COMMIT_FORK;
}

static inline size_t run_bin(size_t len) {
    if (!len) return 0;
    size_t b = hold_places(len) - 1;
    return b < CARTO_RUN_BINS ? b : CARTO_RUN_BINS - 1;
}

static inline size_t bits_q16_of(size_t flow, size_t wave) {
    size_t w_lg = hold_lg(wave);
    return flow ? w_lg - hold_lg(flow) : w_lg + ((size_t)1 << HOLD_FRACTION);
}

const char *carto_organ_name(size_t organ) {
    static const char *const names[CARTO_ORGANS] = {
        "L1_LENT", "REGISTERS", "STEPS_OPENS", "CLASS_VOICE",
        "RES_A1_UPPER", "RES_A2_QUOT", "RES_B1_SHEET0", "RES_B2_DOOB",
        "RES_C_CLOSE", "RES_D_LIVE", "DEPART_GUARD", "BORN_READOUT"
    };
    return organ < CARTO_ORGANS ? names[organ] : "UNKNOWN";
}

const char *carto_regime_name(size_t regime) {
    static const char *const names[CARTO_REGIMES] = {
        "LAMINAR", "STRUCTURAL", "COMMIT_FORK"
    };
    return regime < CARTO_REGIMES ? names[regime] : "UNKNOWN";
}

const char *carto_phase_name(size_t phase) {
    static const char *const names[CARTO_PHASES] = {
        "POST_REST", "POST_SEP", "WORD_INT", "OTHER"
    };
    return phase < CARTO_PHASES ? names[phase] : "UNKNOWN";
}

size_t carto_sym_phase(const Holarchy *h, size_t sym) {
    if (!h || !h->binder || !h->binder->settled || sym >= h->binder->kinds) return CARTO_PHASE_OTHER;
    if (h->binder->rest && h->binder->rest[sym]) return CARTO_PHASE_REST;
    if (h->n_cut0 && sym < h->n_cut0 && h->cut0[sym] != CUT_FREE)
        return h->cut0[sym] == CUT_SEP ? CARTO_PHASE_SEP : CARTO_PHASE_WORD;
    if (h->binder->sep && h->binder->sep[sym]) return CARTO_PHASE_SEP;
    return CARTO_PHASE_WORD;
}

size_t carto_pair_index(size_t a, size_t b) {
    if (a > b) { size_t t = a; a = b, b = t; }
    if (a == b || b >= CARTO_ORGANS) return NONE;
    return a * CARTO_ORGANS - ((a * (a + 1)) >> 1) + (b - a - 1);
}

void carto_init(Carto *c) {
    memset(c, 0, sizeof *c);
}

void carto_free(Carto *c) {
    for (size_t i = 0; i < SIMPLEX_STAGES; i++) free(c->stage_buf[i]);
    for (size_t i = 0; i < CARTO_ORGANS; i++) free(c->org_pre[i]), free(c->org_post[i]);
    memset(c, 0, sizeof *c);
}

static void ensure_cap(Carto *c, size_t n) {
    if (n <= c->cap) return;
    size_t cap = room_past(n);
    for (size_t i = 0; i < SIMPLEX_STAGES; i++) c->stage_buf[i] = resized(c->stage_buf[i], cap, sizeof *c->stage_buf[i]);
    for (size_t i = 0; i < CARTO_ORGANS; i++) {
        c->org_pre[i] = resized(c->org_pre[i], cap, sizeof *c->org_pre[i]);
        c->org_post[i] = resized(c->org_post[i], cap, sizeof *c->org_post[i]);
    }
    c->cap = cap;
}

static size_t owner_to_organ(const Holarchy *h, size_t owner) {
    if (!h || owner >= h->n_knowers) return CARTO_ORG_STEPS_OPENS;
    const void *self = h->knower[owner].self;
    if (self == h->binder) return CARTO_ORG_REGISTERS;
    if (self == h) return CARTO_ORG_CLASS;
    return CARTO_ORG_STEPS_OPENS;
}

/* Reconstruct exact wave-conserving pre/post distributions for a pre-resolve() lent/told group. */
static void apportion_wave(size_t *dst, const size_t *src, size_t np, size_t wave) {
    size_t tot = 0;
    for (size_t p = 0; p < np; p++) tot += src[p];
    if (!tot) {
        size_t q = wave / np, r = wave % np;
        for (size_t p = 0; p < np; p++) dst[p] = q + (p < r ? 1 : 0);
        return;
    }
    if (tot == wave) {
        if (dst != src) memcpy(dst, src, np * sizeof *dst);
        return;
    }
    CartoWide phase = 0;
    for (size_t p = 0; p < np; p++) {
        CartoWide num = (CartoWide)src[p] * wave + phase;
        dst[p] = (size_t)(num / tot);
        phase = num % tot;
    }
}

static void build_lent_organ(Carto *c, size_t org, const size_t *flow, const size_t *gave, size_t np, size_t wave) {
    size_t h_tot = 0;
    for (size_t p = 0; p < np; p++) h_tot += gave[p];
    if (!h_tot || h_tot > wave) return;
    size_t *pre = c->org_pre[org], *post = c->org_post[org];
    memcpy(post, flow, np * sizeof *post);
    apportion_wave(post, post, np, wave);
    for (size_t p = 0; p < np; p++) pre[p] = post[p] >= gave[p] ? post[p] - gave[p] : 0;
    apportion_wave(pre, pre, np, wave);
    c->org_active[org] = true;
}

static size_t lent_dealt_part(size_t held, const Lent *l, size_t i) {
    if (!held || !l->total || i >= l->len) return 0;
    size_t t = l->total, sh = 0;
    while ((t >> sh) >> (SPAN_PLACES >> 1)) sh++;
    size_t den = t >> sh;
    if (!den) return 0;
    size_t a = (size_t)(((CartoWide)held * ((l->before[i] + l->mass[i]) >> sh)) / den);
    size_t b = (size_t)(((CartoWide)held * (l->before[i] >> sh)) / den);
    return a >= b ? a - b : 0;
}

static size_t lent_pre_held(const Simplex *s, size_t j, size_t rem_wave) {
    const Lent *l = &s->lent[j];
    if (!l->total || !rem_wave) return 0;
    size_t K = (size_t)1 << (SPAN_PLACES >> 1 >> 1);
    if (l->priced) return (size_t)(((CartoWide)rem_wave * l->total) / K);
    if (l->whole) {
        size_t all = l->least * K + l->total, ws = 0;
        while ((all >> ws) >> (SPAN_PLACES >> 1)) ws++;
        return (all >> ws) ? (size_t)(((CartoWide)rem_wave * (l->total >> ws)) / (all >> ws)) : 0;
    }
    size_t cls = hold_places(l->total) < SPAN_PLACES ? hold_places(l->total) : SPAN_PLACES;
    const Tube *tb = j < s->n_lent_tubes ? &s->lent_tubes[j][cls] : NULL;
    size_t t = l->total, all = t + l->len, as = 0;
    while ((all >> as) >> (SPAN_PLACES >> 1)) as++;
    size_t first = (all >> as) ? (size_t)(((CartoWide)K * (t >> as)) / (all >> as)) : K;
    if (l->claims) first = t < K ? t : K;
    size_t hc = (tb ? tb->carried : 0) + first;
    size_t ht = (tb ? tb->carried + tb->missed : 0) + K, hs = 0;
    while ((ht >> hs) >> (SPAN_PLACES >> 1)) hs++;
    return (ht >> hs) ? (size_t)(((CartoWide)rem_wave * (hc >> hs)) / (ht >> hs)) : 0;
}

static void unpack_flowed(const Lent *l, const size_t *fallback, size_t np, size_t wave, size_t *out) {
    if (!l || !l->flowed || !l->len) {
        memcpy(out, fallback, np * sizeof *out);
        return;
    }
    bool *seen = nought(np, sizeof *seen);
    size_t inc_sum = 0, fb_rem = 0;
    for (size_t i = 0; i < l->len; i++) {
        size_t p = l->port[i];
        if (p < np) seen[p] = true, out[p] = l->flowed[i], inc_sum += l->flowed[i];
    }
    for (size_t p = 0; p < np; p++)
        if (!seen[p]) fb_rem += fallback[p];
    size_t need = wave >= inc_sum ? wave - inc_sum : 0;
    size_t miss = 0;
    for (size_t p = 0; p < np; p++) if (!seen[p]) miss++;
    if (miss) {
        if (fb_rem) {
            CartoWide phase = 0;
            for (size_t p = 0; p < np; p++) {
                if (seen[p]) continue;
                CartoWide num = (CartoWide)fallback[p] * need + phase;
                out[p] = (size_t)(num / fb_rem);
                phase = num % fb_rem;
            }
        } else {
            size_t q = need / miss, r = need % miss;
            for (size_t p = 0; p < np; p++)
                if (!seen[p]) out[p] = q + (r ? (r--, 1) : 0);
        }
    }
    apportion_wave(out, out, np, wave);
    free(seen);
}

static void on_stage(void *self, const Simplex *s, size_t stage, const size_t *drive) {
    Carto *c = self;
    if (!c || stage >= SIMPLEX_STAGES || !s->n_ports) return;
    size_t np = s->n_ports;
    ensure_cap(c, np);
    c->n_ports = np;
    c->wave = s->wave;
    memcpy(c->stage_buf[stage], drive, np * sizeof *drive);

    if (stage == SIMPLEX_STAGE_FLOW) {
        c->captured = true;
        memset(c->org_active, 0, sizeof c->org_active);
        const Holarchy *h = c->h;

        /* 1. Extract exact sequential pre/post snapshots for told knowers. */
        size_t *pre_told = nought(np, sizeof *pre_told);
        if (s->n_told) {
            size_t *snap_a = nought(np, sizeof *snap_a), *snap_b = nought(np, sizeof *snap_b);
            for (size_t x = 0; x < s->n_told; x++) {
                size_t j = s->told[x];
                const Lent *l = &s->lent[j];
                if (!l->len || !l->flowed) continue;
                unpack_flowed(l, drive, np, s->wave, snap_a);
                if (!x) memcpy(pre_told, snap_a, np * sizeof *pre_told);
                if (x + 1 < s->n_told && s->lent[s->told[x + 1]].flowed)
                    unpack_flowed(&s->lent[s->told[x + 1]], drive, np, s->wave, snap_b);
                else
                    memcpy(snap_b, drive, np * sizeof *snap_b);
                size_t org = (h && h->n_knowers) ? owner_to_organ(h, (j - SIMPLEX_TOLD) % h->n_knowers) : CARTO_ORG_STEPS_OPENS;
                if (org < CARTO_ORG_PRE_RESOLVE) {
                    if (!c->org_active[org]) {
                        memcpy(c->org_pre[org], snap_a, np * sizeof *snap_a);
                        memcpy(c->org_post[org], snap_b, np * sizeof *snap_b);
                        c->org_active[org] = true;
                    } else {
                        for (size_t p = 0; p < np; p++) {
                            size_t cur = c->org_post[org][p];
                            if (snap_b[p] >= snap_a[p]) c->org_post[org][p] = cur + (snap_b[p] - snap_a[p]);
                            else c->org_post[org][p] = cur >= (snap_a[p] - snap_b[p]) ? cur - (snap_a[p] - snap_b[p]) : 0;
                        }
                        apportion_wave(c->org_post[org], c->org_post[org], np, s->wave);
                    }
                }
            }
            free(snap_a), free(snap_b);
        } else {
            memcpy(pre_told, drive, np * sizeof *pre_told);
        }

        /* 2. Extract exact pre-told shares (REGISTERS, L1_LENT, STEPS_OPENS) against pre_told[]. */
        size_t *gave[CARTO_ORG_PRE_RESOLVE];
        bool any[CARTO_ORG_PRE_RESOLVE] = {0};
        for (size_t a = 0; a < CARTO_ORG_PRE_RESOLVE; a++) gave[a] = NULL;
        size_t lim = s->n_lent < SIMPLEX_TOLD ? s->n_lent : SIMPLEX_TOLD;
        size_t rem_w = s->wave;
        for (size_t pass = 0; pass <= 1; pass++) {
            for (size_t j = 0; j < lim; j++) {
                const Lent *l = &s->lent[j];
                if (!l->len || !l->total || l->escape) continue;
                if ((pass == 0) != l->priced) continue;
                size_t held = lent_pre_held(s, j, rem_w);
                if (!held) continue;
                rem_w = rem_w >= held ? rem_w - held : 0;
                size_t org = CARTO_ORG_L1_LENT;
                if (l->claims) {
                    size_t owner = h ? holarchy_share_owner(h, j) : NONE;
                    org = owner != NONE ? owner_to_organ(h, owner) : CARTO_ORG_STEPS_OPENS;
                }
                if (org >= CARTO_ORG_PRE_RESOLVE) continue;
                if (!gave[org]) gave[org] = nought(np, sizeof *gave[org]);
                for (size_t i = 0; i < l->len; i++) {
                    size_t p = l->port[i];
                    if (p < np) gave[org][p] += lent_dealt_part(held, l, i);
                }
                any[org] = true;
            }
        }
        for (size_t a = 0; a < CARTO_ORG_PRE_RESOLVE; a++) {
            if (any[a] && !c->org_active[a]) build_lent_organ(c, a, pre_told, gave[a], np, s->wave);
            free(gave[a]);
        }
        free(pre_told);
        /* Default Resonance sub-stages to flow until resonance_apply runs. */
        for (size_t st = SIMPLEX_STAGE_RES_A1; st <= SIMPLEX_STAGE_BORN; st++)
            memcpy(c->stage_buf[st], drive, np * sizeof *drive);
    } else if (stage == SIMPLEX_STAGE_SPELLING) {
        /* If bridge does not fire, Resonance sub-stages equal SPELLING (zero delta). */
        for (size_t st = SIMPLEX_STAGE_RES_A1; st <= SIMPLEX_STAGE_RES_LIVE; st++)
            memcpy(c->stage_buf[st], drive, np * sizeof *drive);
    }
}

void carto_attach(Carto *c, Holarchy *h) {
    c->h = h;
    c->captured = false;
    c->have_places = false;
    c->have_h = false;
    h->lv[0].m.stage_traced = on_stage;
    h->lv[0].m.stage_trace_self = c;
}

void carto_detach(Carto *c, Holarchy *h) {
    if (h->lv[0].m.stage_trace_self == c) {
        h->lv[0].m.stage_traced = NULL;
        h->lv[0].m.stage_trace_self = NULL;
    }
    c->h = NULL;
}

void carto_flush_runs(CartoMobility *m) {
    if (m->cur_lam_run) {
        m->lam_run[run_bin(m->cur_lam_run)]++;
        m->cur_lam_run = 0;
    }
    m->cur_fork_gap = 0;
    m->have_fork = false;
}

void carto_begin_passage(Carto *c, const Holarchy *h) {
    carto_flush_runs(&c->sum.mob);
    c->captured = false;
    c->last_n_places = h ? h->lv[0].m.n_places : 0;
    c->have_places = h != NULL;
    c->last_h_q16 = 0;
    c->have_h = false;
    c->last_macro_sw = h ? h->res.sheet_switches : 0;
    c->last_poison_ev = h ? h->res.poison_events : 0;
    c->last_interf_pos = h ? h->res.interf_pos_q16 : 0;
    c->last_interf_neg = h ? h->res.interf_neg_q16 : 0;
    c->last_cancel = h ? h->res.cancel_ports : 0;
}

static void record_mobility(CartoMobility *m, size_t flow, size_t arc, bool has_arc, size_t wave, size_t phase) {
    size_t reg = regime_of(flow, wave);
    if (phase >= CARTO_PHASES) phase = CARTO_PHASE_OTHER;
    m->steps[reg]++;
    if (!flow) m->zero_flow[reg]++;
    m->flow_bits_q16[reg] += bits_q16_of(flow, wave);
    if (has_arc) m->arc_bits_q16[reg] += bits_q16_of(arc, wave);
    m->phase_regime[phase][reg]++;
    if (reg == CARTO_LAMINAR) {
        m->cur_lam_run++;
    } else if (m->cur_lam_run) {
        m->lam_run[run_bin(m->cur_lam_run)]++;
        m->cur_lam_run = 0;
    }
    if (reg == CARTO_COMMIT_FORK) {
        if (m->have_fork) m->fork_gap[run_bin(m->cur_fork_gap + 1)]++;
        m->cur_fork_gap = 0;
        m->have_fork = true;
    } else if (m->have_fork) {
        m->cur_fork_gap++;
    }
}

void carto_hear_bulk(CartoMobility *m, size_t flow, size_t wave, size_t phase) {
    record_mobility(m, flow, 0, false, wave, phase);
}

static void set_stage_organ(Carto *c, size_t org, size_t pre_st, size_t post_st, size_t np) {
    memcpy(c->org_pre[org], c->stage_buf[pre_st], np * sizeof(size_t));
    memcpy(c->org_post[org], c->stage_buf[post_st], np * sizeof(size_t));
    c->org_active[org] = true;
}

void carto_step_truth(Carto *c, const Holarchy *h, size_t y, size_t prev_phase) {
    if (!c->captured || !c->n_ports || !c->wave) return;
    size_t np = c->n_ports, wave = c->wave;
    const Simplex *m = &h->lv[0].m;
    CartoComma *cm = &c->sum.comma;

    /* Guard against legacy DURATIONS / RELEASE_TEXT regressions in unified mode. */
    if (memcmp(c->stage_buf[SIMPLEX_STAGE_FLOW], c->stage_buf[SIMPLEX_STAGE_DURATIONS], np * sizeof(size_t)) != 0 ||
        memcmp(c->stage_buf[SIMPLEX_STAGE_DURATIONS], c->stage_buf[SIMPLEX_STAGE_RELEASE], np * sizeof(size_t)) != 0)
        cm->legacy_dur_rel_steps++;

    /* Decompose FiberedResonance sub-stages + Depart/Guard + opt-in Born readout cleanly. */
    set_stage_organ(c, CARTO_ORG_RES_A1, SIMPLEX_STAGE_SPELLING, SIMPLEX_STAGE_RES_A1, np);
    set_stage_organ(c, CARTO_ORG_RES_A2, SIMPLEX_STAGE_RES_A1, SIMPLEX_STAGE_RES_A2, np);
    set_stage_organ(c, CARTO_ORG_RES_B1, SIMPLEX_STAGE_RES_A2, SIMPLEX_STAGE_RES_B1, np);
    set_stage_organ(c, CARTO_ORG_RES_B2, SIMPLEX_STAGE_RES_B1, SIMPLEX_STAGE_RES_B2, np);
    set_stage_organ(c, CARTO_ORG_RES_C, SIMPLEX_STAGE_RES_B2, SIMPLEX_STAGE_RES_C, np);
    set_stage_organ(c, CARTO_ORG_RES_LIVE, SIMPLEX_STAGE_RES_C, SIMPLEX_STAGE_RES_LIVE, np);
    set_stage_organ(c, CARTO_ORG_DEPART_GUARD, SIMPLEX_STAGE_BRIDGE_OUT, SIMPLEX_STAGE_GUARD, np);
    set_stage_organ(c, CARTO_ORG_BORN, SIMPLEX_STAGE_GUARD, SIMPLEX_STAGE_BORN, np);

    size_t py = (y != NONE && y < m->port_of_len) ? m->port_of[y] : NONE;
    if (py >= np) py = NONE;
    const size_t *f0 = c->stage_buf[SIMPLEX_STAGE_FLOW];
    const size_t *fn = c->stage_buf[SIMPLEX_STAGE_BORN];
    size_t flow_y = py != NONE ? f0[py] : 0;
    size_t arc_y = py != NONE ? fn[py] : 0;
    size_t reg = py != NONE ? regime_of(flow_y, wave) : CARTO_COMMIT_FORK;

    if (y != NONE) {
        record_mobility(&c->sum.mob, flow_y, arc_y, true, wave, prev_phase);
    }
    if (c->have_places) {
        if (m->n_places > c->last_n_places) {
            size_t d = m->n_places - c->last_n_places;
            c->sum.mob.ans_pushes[reg] += d;
            cm->ans_push_live += d;
        } else if (c->last_n_places > m->n_places) {
            size_t d = c->last_n_places - m->n_places;
            c->sum.mob.ans_pops[reg] += d;
            cm->ans_pop_live += d;
        }
    }
    c->last_n_places = m->n_places;
    c->have_places = true;

    cm->steps++;
    if (py != NONE) cm->truth_steps++;

    /* Exact Q16 susceptibility & Law-of-Total-Variance on final emitted drive fn[]. */
    size_t mu_q16 = 0;
    size_t I_q16 = simplex_wave_susceptibility(fn, np, wave, &mu_q16);
    cm->mu_sum_q16 += mu_q16;
    cm->mu_sq_sum_q16 += (size_t)(((CartoWide)mu_q16 * mu_q16) >> HOLD_FRACTION);
    cm->within_I_sum_q16 += I_q16;
    cm->sqrt_I_sum_q8 += transport_root(I_q16);
    if (py != NONE) {
        size_t hy = bits_q16_of(arc_y, wave);
        cm->realized_h_sum_q16 += hy;
        cm->realized_h_sq_sum_q16 += (size_t)(((CartoWide)hy * hy) >> HOLD_FRACTION);
        if (c->have_h) {
            if (hy < c->last_h_q16) cm->closure_gain_q16 += c->last_h_q16 - hy;
            else if (hy > c->last_h_q16) cm->closure_loss_q16 += hy - c->last_h_q16;
        }
        c->last_h_q16 = hy;
        c->have_h = true;
    }

    /* Whole-step mouth warp TV(flow, final_drive) and realized help/harm. */
    size_t warp_up = 0;
    for (size_t p = 0; p < np; p++)
        if (fn[p] > f0[p]) warp_up += fn[p] - f0[p];
    acc_wave(&cm->warp_tv_hi, &cm->warp_tv_lo, warp_up, wave);
    if (py != NONE && arc_y != flow_y) {
        size_t bf = bits_q16_of(flow_y, wave), ba = bits_q16_of(arc_y, wave);
        if (ba < bf) cm->warp_help_steps++, cm->warp_help_q16 += bf - ba;
        else if (ba > bf) cm->warp_harm_steps++, cm->warp_harm_q16 += ba - bf;
    }

    /* Compute simplex mass-conservation check, port-delta TV, and realized truth lift per organ. */
    size_t loud[CARTO_ORGANS] = {0};
    for (size_t a = 0; a < CARTO_ORGANS; a++) {
        if (!c->org_active[a]) continue;
        const size_t *pre = c->org_pre[a], *post = c->org_post[a];
        size_t up = 0, dn = 0;
        for (size_t p = 0; p < np; p++) {
            if (post[p] > pre[p]) up += post[p] - pre[p];
            else if (pre[p] > post[p]) dn += pre[p] - post[p];
        }
        if (up != dn) cm->simplex_sum_mismatch++;
        loud[a] = up;
        if (!up) { c->org_active[a] = false; continue; }
        cm->active_steps[a]++;
        acc_wave(&cm->loud_hi[a], &cm->loud_lo[a], up, wave);
        acc_wave(&cm->loud_reg_hi[a][reg], &cm->loud_reg_lo[a][reg], up, wave);
        if (up > cm->peak_loud[a]) cm->peak_loud[a] = up;
        if (py != NONE) {
            size_t bpre = bits_q16_of(pre[py], wave), bpost = bits_q16_of(post[py], wave);
            if (bpost < bpre) cm->help_steps[a]++, cm->help_bits_q16[a] += bpre - bpost;
            else if (bpost > bpre) cm->harm_steps[a]++, cm->harm_bits_q16[a] += bpost - bpre;
        }
    }

    /* Exact 66-pair port-delta opposition, alignment, and signed-free inner-product sign for 3-chart frustration. */
    bool pair_neg[CARTO_ORGANS][CARTO_ORGANS];
    memset(pair_neg, 0, sizeof pair_neg);
    for (size_t a = 0; a < CARTO_ORGANS; a++) {
        if (!loud[a]) continue;
        const size_t *pre_a = c->org_pre[a], *post_a = c->org_post[a];
        for (size_t b = a + 1; b < CARTO_ORGANS; b++) {
            if (!loud[b]) continue;
            const size_t *pre_b = c->org_pre[b], *post_b = c->org_post[b];
            size_t idx = carto_pair_index(a, b);
            cm->pair_coact[idx]++;
            size_t opp = 0, align = 0;
            CartoWide ip_pos = 0, ip_neg = 0;
            for (size_t p = 0; p < np; p++) {
                size_t au = post_a[p] > pre_a[p] ? post_a[p] - pre_a[p] : 0;
                size_t ad = pre_a[p] > post_a[p] ? pre_a[p] - post_a[p] : 0;
                size_t bu = post_b[p] > pre_b[p] ? post_b[p] - pre_b[p] : 0;
                size_t bd = pre_b[p] > post_b[p] ? pre_b[p] - post_b[p] : 0;
                if (au && bd) opp += au < bd ? au : bd, ip_neg += (CartoWide)au * bd;
                if (ad && bu) opp += ad < bu ? ad : bu, ip_neg += (CartoWide)ad * bu;
                if (au && bu) align += au < bu ? au : bu, ip_pos += (CartoWide)au * bu;
                if (ad && bd) align += ad < bd ? ad : bd, ip_pos += (CartoWide)ad * bd;
            }
            acc_wave(&cm->pair_opp_hi[idx], &cm->pair_opp_lo[idx], opp >> 1, wave);
            acc_wave(&cm->pair_align_hi[idx], &cm->pair_align_lo[idx], align >> 1, wave);
            if (ip_neg > ip_pos) pair_neg[a][b] = true;
        }
    }
    /* ChartSubmodularity.three_lines_frustration_witness: detect frustrated active organ triangles. */
    size_t f3 = 0;
    for (size_t a = 0; a < CARTO_ORGANS; a++) {
        if (!loud[a]) continue;
        for (size_t b = a + 1; b < CARTO_ORGANS; b++) {
            if (!pair_neg[a][b]) continue;
            for (size_t k = b + 1; k < CARTO_ORGANS; k++)
                if (pair_neg[a][k] && pair_neg[b][k]) f3++;
        }
    }
    if (f3) cm->frust3_steps++, cm->frust3_triples += f3;
    const FiberedResonance *res = &h->res;
    if (res->sheet_switches > c->last_macro_sw) cm->macro_switches += res->sheet_switches - c->last_macro_sw;
    if (res->poison_events > c->last_poison_ev) cm->poison_events += res->poison_events - c->last_poison_ev;
    if (res->interf_pos_q16 > c->last_interf_pos) cm->interf_pos_q16 += res->interf_pos_q16 - c->last_interf_pos;
    if (res->interf_neg_q16 > c->last_interf_neg) cm->interf_neg_q16 += res->interf_neg_q16 - c->last_interf_neg;
    if (res->cancel_ports > c->last_cancel) cm->interf_cancel_ports += res->cancel_ports - c->last_cancel;
    c->last_macro_sw = res->sheet_switches, c->last_poison_ev = res->poison_events;
    c->last_interf_pos = res->interf_pos_q16, c->last_interf_neg = res->interf_neg_q16, c->last_cancel = res->cancel_ports;
    cm->turn_gamma_sum_q16 += res->gamma_turn_q16;
    if (res->cancel_ports) cm->beam_escape_ok++;
    size_t mm_h = 0, mm_d = 0;
    for (size_t mi = 0; mi < MILL_PAIRS; mi++) {
        if (res->millman[mi].heat_q16 > mm_h) mm_h = res->millman[mi].heat_q16;
        mm_d += res->millman[mi].deposits;
    }
    if (mm_h > cm->millman_heat_q16) cm->millman_heat_q16 = mm_h;
    if (mm_d > cm->millman_deposits) cm->millman_deposits = mm_d;
    c->captured = false;
}

size_t carto_phase_mi_q16(const CartoMobility *m) {
    size_t row[CARTO_PHASES] = {0}, col[CARTO_REGIMES] = {0}, tot = 0;
    for (size_t b = 0; b < CARTO_PHASES; b++)
        for (size_t r = 0; r < CARTO_REGIMES; r++) {
            size_t n = m->phase_regime[b][r];
            row[b] += n, col[r] += n, tot += n;
        }
    if (!tot) return 0;
    size_t lg_tot = hold_lg(tot);
    CartoWide pos = 0, neg = 0;
    for (size_t b = 0; b < CARTO_PHASES; b++) {
        if (!row[b]) continue;
        size_t lg_r = hold_lg(row[b]);
        for (size_t r = 0; r < CARTO_REGIMES; r++) {
            size_t n = m->phase_regime[b][r];
            if (!n || !col[r]) continue;
            size_t num_lg = hold_lg(n) + lg_tot;
            size_t den_lg = lg_r + hold_lg(col[r]);
            if (num_lg >= den_lg) pos += (CartoWide)n * (num_lg - den_lg);
            else neg += (CartoWide)n * (den_lg - num_lg);
        }
    }
    return pos > neg ? (size_t)((pos - neg) / tot) : 0;
}

static inline void merge_wave(size_t *dhi, size_t *dlo, size_t shi, size_t slo, size_t wave) {
    *dhi += shi;
    acc_wave(dhi, dlo, slo, wave);
}

void carto_merge(CartoSummary *dst, const CartoSummary *src) {
    size_t wave = (size_t)1 << (SPAN_PLACES >> 1);
    for (size_t r = 0; r < CARTO_REGIMES; r++) {
        dst->mob.steps[r] += src->mob.steps[r];
        dst->mob.zero_flow[r] += src->mob.zero_flow[r];
        dst->mob.flow_bits_q16[r] += src->mob.flow_bits_q16[r];
        dst->mob.arc_bits_q16[r] += src->mob.arc_bits_q16[r];
        dst->mob.ans_pushes[r] += src->mob.ans_pushes[r];
        dst->mob.ans_pops[r] += src->mob.ans_pops[r];
    }
    for (size_t b = 0; b < CARTO_RUN_BINS; b++) {
        dst->mob.lam_run[b] += src->mob.lam_run[b];
        dst->mob.fork_gap[b] += src->mob.fork_gap[b];
    }
    for (size_t p = 0; p < CARTO_PHASES; p++)
        for (size_t r = 0; r < CARTO_REGIMES; r++)
            dst->mob.phase_regime[p][r] += src->mob.phase_regime[p][r];

    CartoComma *dc = &dst->comma;
    const CartoComma *sc = &src->comma;
    dc->steps += sc->steps;
    dc->truth_steps += sc->truth_steps;
    for (size_t a = 0; a < CARTO_ORGANS; a++) {
        dc->active_steps[a] += sc->active_steps[a];
        merge_wave(&dc->loud_hi[a], &dc->loud_lo[a], sc->loud_hi[a], sc->loud_lo[a], wave);
        if (sc->peak_loud[a] > dc->peak_loud[a]) dc->peak_loud[a] = sc->peak_loud[a];
        for (size_t r = 0; r < CARTO_REGIMES; r++)
            merge_wave(&dc->loud_reg_hi[a][r], &dc->loud_reg_lo[a][r], sc->loud_reg_hi[a][r], sc->loud_reg_lo[a][r], wave);
        dc->help_steps[a] += sc->help_steps[a];
        dc->harm_steps[a] += sc->harm_steps[a];
        dc->help_bits_q16[a] += sc->help_bits_q16[a];
        dc->harm_bits_q16[a] += sc->harm_bits_q16[a];
    }
    for (size_t i = 0; i < CARTO_PAIRS; i++) {
        dc->pair_coact[i] += sc->pair_coact[i];
        merge_wave(&dc->pair_opp_hi[i], &dc->pair_opp_lo[i], sc->pair_opp_hi[i], sc->pair_opp_lo[i], wave);
        merge_wave(&dc->pair_align_hi[i], &dc->pair_align_lo[i], sc->pair_align_hi[i], sc->pair_align_lo[i], wave);
    }
    merge_wave(&dc->warp_tv_hi, &dc->warp_tv_lo, sc->warp_tv_hi, sc->warp_tv_lo, wave);
    dc->warp_help_steps += sc->warp_help_steps;
    dc->warp_harm_steps += sc->warp_harm_steps;
    dc->warp_help_q16 += sc->warp_help_q16;
    dc->warp_harm_q16 += sc->warp_harm_q16;
    dc->simplex_sum_mismatch += sc->simplex_sum_mismatch;
    dc->legacy_dur_rel_steps += sc->legacy_dur_rel_steps;
    dc->mu_sum_q16 += sc->mu_sum_q16;
    dc->mu_sq_sum_q16 += sc->mu_sq_sum_q16;
    dc->within_I_sum_q16 += sc->within_I_sum_q16;
    dc->sqrt_I_sum_q8 += sc->sqrt_I_sum_q8;
    dc->realized_h_sum_q16 += sc->realized_h_sum_q16;
    dc->realized_h_sq_sum_q16 += sc->realized_h_sq_sum_q16;
    dc->frust3_steps += sc->frust3_steps;
    dc->frust3_triples += sc->frust3_triples;
    dc->closure_gain_q16 += sc->closure_gain_q16;
    dc->closure_loss_q16 += sc->closure_loss_q16;
    dc->ans_push_live += sc->ans_push_live;
    dc->ans_pop_live += sc->ans_pop_live;
    dc->macro_switches += sc->macro_switches;
    dc->poison_events += sc->poison_events;
    dc->beam_escape_ok += sc->beam_escape_ok;
    dc->interf_pos_q16 += sc->interf_pos_q16;
    dc->interf_neg_q16 += sc->interf_neg_q16;
    dc->interf_cancel_ports += sc->interf_cancel_ports;
    if (sc->millman_heat_q16 > dc->millman_heat_q16) dc->millman_heat_q16 = sc->millman_heat_q16;
    if (sc->millman_deposits > dc->millman_deposits) dc->millman_deposits = sc->millman_deposits;
    dc->turn_gamma_sum_q16 += sc->turn_gamma_sum_q16;
}

static size_t wave_milli_per(size_t hi, size_t lo, size_t denom, size_t wave) {
    if (!denom || !wave) return 0;
    CartoWide tot = (CartoWide)hi * wave + lo;
    return (size_t)((tot * carto_milli()) / ((CartoWide)denom * wave));
}

static size_t q16_milli_per(size_t q16, size_t denom) {
    if (!denom) return 0;
    return (size_t)(((CartoWide)q16 * carto_milli()) / ((CartoWide)denom << HOLD_FRACTION));
}

static size_t var_q16_of(size_t sum_q16, size_t sq_sum_q16, size_t n) {
    if (!n) return 0;
    size_t mean_q16 = sum_q16 / n;
    size_t mean_sq_q16 = (size_t)(((CartoWide)mean_q16 * mean_q16) >> HOLD_FRACTION);
    size_t e_sq_q16 = sq_sum_q16 / n;
    return e_sq_q16 > mean_sq_q16 ? e_sq_q16 - mean_sq_q16 : 0;
}

void carto_write_tsv(const CartoSummary *s, FILE *out, const char *label) {
    size_t wave = (size_t)1 << (SPAN_PLACES >> 1), milli = carto_milli();
    const CartoMobility *m = &s->mob;
    const CartoComma *c = &s->comma;
    size_t tot_steps = 0;
    for (size_t r = 0; r < CARTO_REGIMES; r++) tot_steps += m->steps[r];
    if (!tot_steps) return;

    for (size_t r = 0; r < CARTO_REGIMES; r++) {
        size_t n = m->steps[r];
        fprintf(out, "MOBILITY\t%s\t%s\tsteps=%zu\tshare_pm=%zu\tflow_mb=%zu\tarc_mb=%zu\tzeros=%zu\tans_push=%zu\tans_pop=%zu\n",
                label, carto_regime_name(r), n,
                (size_t)((CartoWide)n * milli / tot_steps),
                q16_milli_per(m->flow_bits_q16[r], n),
                q16_milli_per(m->arc_bits_q16[r], n),
                m->zero_flow[r], m->ans_pushes[r], m->ans_pops[r]);
    }
    fprintf(out, "PHASE_LOCK\t%s\tmi_mb=%zu", label, q16_milli_per(carto_phase_mi_q16(m), 1));
    for (size_t p = 0; p < CARTO_PHASES; p++)
        fprintf(out, "\t%s=%zu,%zu,%zu", carto_phase_name(p),
                m->phase_regime[p][CARTO_LAMINAR],
                m->phase_regime[p][CARTO_STRUCTURAL],
                m->phase_regime[p][CARTO_COMMIT_FORK]);
    fputc('\n', out);

    fprintf(out, "RUNS\t%s\tlam=", label);
    for (size_t b = 0; b < CARTO_RUN_BINS; b++) fprintf(out, "%s%zu", b ? "," : "", m->lam_run[b]);
    fprintf(out, "\tfork_gap=");
    for (size_t b = 0; b < CARTO_RUN_BINS; b++) fprintf(out, "%s%zu", b ? "," : "", m->fork_gap[b]);
    fputc('\n', out);

    fprintf(out, "WARP\t%s\tsteps=%zu\ttruth=%zu\ttv_pm=%zu\thelp_n=%zu\thelp_mb=%zu\tharm_n=%zu\tharm_mb=%zu\tsum_err=%zu\n",
            label, c->steps, c->truth_steps,
            wave_milli_per(c->warp_tv_hi, c->warp_tv_lo, c->steps, wave),
            c->warp_help_steps, q16_milli_per(c->warp_help_q16, c->truth_steps),
            c->warp_harm_steps, q16_milli_per(c->warp_harm_q16, c->truth_steps),
            c->simplex_sum_mismatch);

    if (c->steps) {
        size_t e_I = c->within_I_sum_q16 / c->steps;
        size_t var_mu = var_q16_of(c->mu_sum_q16, c->mu_sq_sum_q16, c->steps);
        size_t var_h = var_q16_of(c->realized_h_sum_q16, c->realized_h_sq_sum_q16, c->truth_steps);
        size_t e_sq_I = c->sqrt_I_sum_q8 / c->steps;
        size_t sq_e_sq_I = e_sq_I * e_sq_I; /* Q8^2 == Q16 */
        size_t save_pm = (e_I && e_I > sq_e_sq_I) ? (size_t)(((CartoWide)(e_I - sq_e_sq_I) * milli) / e_I) : 0;
        fprintf(out, "SUSCEPT\t%s\tmu_mb=%zu\twithin_I_mb2=%zu\tbetween_var_mu_mb2=%zu\trealized_var_h_mb2=%zu\tadaptive_save_pm=%zu\n",
                label, q16_milli_per(c->mu_sum_q16, c->steps),
                q16_milli_per(e_I, 1), q16_milli_per(var_mu, 1), q16_milli_per(var_h, 1), save_pm);
        fprintf(out, "FRUST3\t%s\tsteps=%zu\ttriples=%zu\n", label, c->frust3_steps, c->frust3_triples);
        size_t cg = c->closure_gain_q16, cl = c->closure_loss_q16;
        bool net_pos = cg >= cl;
        fprintf(out, "CARTO_FUN\t%s\tclosure_gain_mb=%zu\tclosure_loss_mb=%zu\tnet_closure_mb=%s%zu"
                     "\tans_push_live=%zu\tans_pop_live=%zu\n",
                label, q16_milli_per(cg, c->truth_steps), q16_milli_per(cl, c->truth_steps),
                net_pos ? "+" : "-",
                q16_milli_per(net_pos ? cg - cl : cl - cg, c->truth_steps),
                c->ans_push_live, c->ans_pop_live);
        size_t i_tot = c->interf_pos_q16 + c->interf_neg_q16;
        size_t icanc_pm = i_tot ? (size_t)(((CartoWide)c->interf_neg_q16 * milli) / i_tot) : 0;
        fprintf(out, "CARTO_BASIN\t%s\tmacro_switches=%zu\tpoison_events=%zu\tbeam_escape_ok=%zu"
                     "\tinterf_cancel_pm=%zu\tmillman_heat_mb2=%zu\tmillman_deposits=%zu\tturn_gamma_pm=%zu\n",
                label, c->macro_switches, c->poison_events, c->beam_escape_ok, icanc_pm,
                q16_milli_per(c->millman_heat_q16, 1), c->millman_deposits,
                q16_milli_per(c->turn_gamma_sum_q16, c->steps));
    }

    for (size_t a = 0; a < CARTO_ORGANS; a++) {
        if (!c->active_steps[a]) continue;
        fprintf(out, "ORGAN\t%s\t%s\tact=%zu\tloud_pm=%zu\tact_loud_pm=%zu\tpeak_pm=%zu\tlam_pm=%zu\tstr_pm=%zu\tfork_pm=%zu\thelp_n=%zu\thelp_mb=%zu\tharm_n=%zu\tharm_mb=%zu\n",
                label, carto_organ_name(a), c->active_steps[a],
                wave_milli_per(c->loud_hi[a], c->loud_lo[a], c->steps, wave),
                wave_milli_per(c->loud_hi[a], c->loud_lo[a], c->active_steps[a], wave),
                wave_milli_per(0, c->peak_loud[a], 1, wave),
                wave_milli_per(c->loud_reg_hi[a][CARTO_LAMINAR], c->loud_reg_lo[a][CARTO_LAMINAR], m->steps[CARTO_LAMINAR], wave),
                wave_milli_per(c->loud_reg_hi[a][CARTO_STRUCTURAL], c->loud_reg_lo[a][CARTO_STRUCTURAL], m->steps[CARTO_STRUCTURAL], wave),
                wave_milli_per(c->loud_reg_hi[a][CARTO_COMMIT_FORK], c->loud_reg_lo[a][CARTO_COMMIT_FORK], m->steps[CARTO_COMMIT_FORK], wave),
                c->help_steps[a], q16_milli_per(c->help_bits_q16[a], c->truth_steps),
                c->harm_steps[a], q16_milli_per(c->harm_bits_q16[a], c->truth_steps));
    }

    for (size_t a = 0; a < CARTO_ORGANS; a++) {
        for (size_t b = a + 1; b < CARTO_ORGANS; b++) {
            size_t idx = carto_pair_index(a, b);
            if (!c->pair_coact[idx]) continue;
            size_t opm = wave_milli_per(c->pair_opp_hi[idx], c->pair_opp_lo[idx], c->steps, wave);
            size_t apm = wave_milli_per(c->pair_align_hi[idx], c->pair_align_lo[idx], c->steps, wave);
            if (!opm && !apm) continue;
            fprintf(out, "PAIR\t%s\t%s\t%s\tcoact=%zu\topp_pm=%zu\talign_pm=%zu\tcoact_opp_pm=%zu\n",
                    label, carto_organ_name(a), carto_organ_name(b),
                    c->pair_coact[idx], opm, apm,
                    wave_milli_per(c->pair_opp_hi[idx], c->pair_opp_lo[idx], c->pair_coact[idx], wave));
        }
    }
}
