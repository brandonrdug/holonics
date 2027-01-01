/* pins.c: Domain-General Closed-Mode PinStack (Hodge/DtN + Maxwell-Calladine + L16 Chiral 3-Cycle)
 * and BoundaryDuality-Faithful Multi-Fiber Circulation (L05 Anti-Lock + L18 Flock Mutual Loss + Gamma=0).
 * Zero floats, zero RNG, zero signed types, zero fixed-width types, zero bare literals > 1. */
#include "holarchy/pins.h"
#include "athena/athena.h"

#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 PinWide;

typedef struct {
    size_t open_op;    /* opening operator unit (NONE if retroactive exchange witness) */
    size_t close_op;   /* expected closing operator unit (NONE if open) */
    size_t close_rest; /* expected closing boundary rest unit (NONE if any learned rest) */
    size_t ent_a;      /* directed source entity unit A */
    size_t ent_b;      /* directed target entity unit B */
    size_t cycle_id;   /* 0 = standalone exchange pin, >0 = chiral k-entity cycle ID (L16) */
    size_t cycle_pos;  /* edge index within chiral cycle */
    size_t cycle_len;  /* cycle order (2 = pair exchange, 3 = chiral 3-cycle, ...) */
    size_t condensed;  /* DtN Schur boundary constraints condensed from closed sub-frames */
    size_t ev_lower_q16, ev_upper_q16, ev_hits, ev_misses; /* [L(H), U(H)] competing belief interval */
    bool resolved;     /* true once discharged by matching directed return + rest */
} ChiralPin;

typedef struct {
    size_t letter;     /* Counters letter index */
    size_t opened_at;  /* symbol clock when opened */
    size_t condensed;  /* Schur-condensed sub-frame constraints from interior closures */
} DelimFrame;

struct PinBody {
    ChiralPin *pins;
    size_t n_pins, pins_cap;
    DelimFrame *delims;
    size_t n_delims, delims_cap;
    size_t *hist_u;    /* bounded ring of recent non-idle/non-sep units for L05 cycle check */
    size_t hist_n, hist_cap, hist_head, reply_hist_n;
    size_t last_ep_tail, last_ep_prev; /* rollback-safe ep_units rollover sync past 128 units */
    size_t next_cycle_id;
    size_t step_rest;  /* active Steps rest symbol (NONE if closed) */
    size_t *pbuf, pbuf_n, pbuf_cap; /* bounded prompt byte trace for chiral query recall */
    size_t rf_out[SPAN_PLACES], rf_out_len, rf_out_pos;
    size_t prompt_delim_open;
    size_t prev_sym;
    size_t idle_streak;
    size_t last_ep_len;
    size_t condensed_total;
    bool cue_b;
    bool cue_known;
    bool sensory_open;
    bool just_closed_delim;
    bool just_closed_step;
    bool just_closed_chiral;
    bool in_word;
    bool post_rest;
    SmithState smith;
    SolenoidLift lift;
};

static inline size_t pin_one(void) { return (size_t)1 << HOLD_FRACTION; }
static inline size_t pin_spell_cap(void) { return SPAN_PLACES; }
static inline size_t pin_hist_default(void) { return SPAN_PLACES; }
static inline size_t pin_cycle_span(void) { return (size_t)1 << (1 + 1); } /* max short-lock period = 4 */

static size_t pin_isqrt(PinWide x) {
    PinWide res = 0, bit = (PinWide)1 << ((SPAN_PLACES << 1) - (1 << 1));
    while (bit > x) bit >>= (1 << 1);
    for (; bit; bit >>= (1 << 1)) {
        if (x >= res + bit) x -= res + bit, res = (res >> 1) + bit;
        else res >>= 1;
    }
    return (size_t)res;
}

/* Exact Gaussian-rational Smith primitive (SmithChart.lean: gaussian_smith_exact). */
void smith_cayley_q32(size_t p, size_t q_mag, bool q_neg, size_t d, SmithPoint *out) {
    if (!out) return;
    memset(out, 0, sizeof *out);
    size_t one = pin_one();
    if (!d) {
        out->gamma.re_mag = one, out->gamma_sq_q16 = one, out->vswr_q8 = one;
        return;
    }
    size_t shift_lim = (size_t)1 << ((SPAN_PLACES >> 1) + (HOLD_FRACTION >> 1));
    while (p >= shift_lim || q_mag >= shift_lim || d >= shift_lim) {
        p >>= 1, q_mag >>= 1, d = (d >> 1) ? (d >> 1) : 1;
    }
    PinWide pw = p, qw = q_mag, dw = d;
    PinWide p2 = pw * pw, q2 = qw * qw, d2 = dw * dw, pq2 = p2 + q2, pd = pw + dw;
    PinWide den = pd * pd + q2;
    if (!den) den = 1;
    PinWide nre_mag = pq2 >= d2 ? pq2 - d2 : d2 - pq2;
    bool nre_neg = pq2 < d2;
    PinWide nim_mag = (qw * dw) << 1;
    PinWide re_q = (nre_mag << HOLD_FRACTION) / den;
    PinWide im_q = (nim_mag << HOLD_FRACTION) / den;
    PinWide four_pd = (pw * dw) << (1 << 1);
    PinWide tp_q = (four_pd << HOLD_FRACTION) / den;
    size_t tpow = tp_q > one ? one : (size_t)tp_q;
    size_t g_sq = one >= tpow ? one - tpow : 0;
    size_t g_mag = pin_isqrt((PinWide)g_sq << HOLD_FRACTION);
    size_t op_g = one + g_mag;
    size_t om_g = op_g ? (size_t)(((PinWide)tpow << HOLD_FRACTION) / op_g) : 0;
    size_t rho = (hold_lg(op_g) - hold_lg(om_g ? om_g : 1)) >> 1;
    PinWide vswr = ((PinWide)op_g << CHAR_BIT) / (PinWide)(om_g ? om_g : 1);
    size_t quad = nre_neg ? (q_neg ? (1 << 1) : 1) : (q_neg ? ((1 << 1) | 1) : 0);
    out->gamma.re_mag = re_q > one ? one : (size_t)re_q;
    out->gamma.re_neg = out->gamma.re_mag ? nre_neg : false;
    out->gamma.im_mag = im_q > one ? one : (size_t)im_q;
    out->gamma.im_neg = out->gamma.im_mag ? q_neg : false;
    out->gamma_sq_q16 = g_sq, out->tpow_q16 = tpow, out->rho_q16 = rho;
    out->vswr_q8 = vswr > SIZE_MAX ? SIZE_MAX : (size_t)vswr;
    out->quadrant = quad, out->exact_passive = (g_sq <= one);
}

/* Exact 8-angle Pythagorean Horner renewal curve over hist_u[] (ReturnScales + pythagorean_phasor_norm_exact). */
void smith_renewal_curve(const size_t *hist_u, size_t hist_n, size_t hist_cap, size_t hist_head,
                         size_t *open_pole_gap_q16, size_t *peak_gamma_q16) {
    if (open_pole_gap_q16) *open_pole_gap_q16 = pin_one();
    if (peak_gamma_q16) *peak_gamma_q16 = 0;
    if (!hist_u || !hist_cap || hist_n <= 1) return;
    size_t lim = hist_n < hist_cap ? hist_n : hist_cap;
    size_t f_hist[SPAN_PLACES] = {0}, comp = 0, open_c = 0;
    for (size_t i = 0; i < lim; i++) {
        size_t u = hist_u[(hist_head + hist_cap - 1 - i) % hist_cap], lag = 0;
        for (size_t j = i + 1; j < lim; j++) {
            size_t v = hist_u[(hist_head + hist_cap - 1 - j) % hist_cap];
            if (v == u) { lag = j - i; break; }
        }
        if (lag && lag < SPAN_PLACES) f_hist[lag]++, comp++;
        else open_c++;
    }
    size_t one = pin_one(), tot = comp + open_c;
    size_t k_q = tot ? (size_t)(((PinWide)comp << HOLD_FRACTION) / tot) : 0;
    if (open_pole_gap_q16) *open_pole_gap_q16 = one >= k_q ? one - k_q : 0;
    if (!comp) return;
    enum : size_t { PY_THREE = (1 << 1) | 1, PY_FOUR = 1 << (1 << 1), PY_FIVE = (1 << (1 << 1)) | 1 };
    const size_t pr[CHAR_BIT] = {1, PY_FOUR, PY_THREE, 0, PY_THREE, PY_FOUR, 1, PY_FOUR};
    const bool   prn[CHAR_BIT] = {false, false, false, false, true, true, true, false};
    const size_t pi[CHAR_BIT] = {0, PY_THREE, PY_FOUR, 1, PY_FOUR, PY_THREE, 0, PY_THREE};
    const bool   pin_n[CHAR_BIT] = {false, true, true, true, true, true, false, false};
    const size_t pd[CHAR_BIT] = {1, PY_FIVE, PY_FIVE, 1, PY_FIVE, PY_FIVE, 1, PY_FIVE};
    size_t peak = 0, max_lag = SPAN_PLACES;
    while (max_lag > 1 && !f_hist[max_lag - 1]) max_lag--;
    for (size_t ang = 0; ang < CHAR_BIT; ang++) {
        size_t ar = 0, ai = 0; bool arn = false, ain = false;
        size_t zr = pr[ang], zi = pi[ang], zd = pd[ang]; bool zrn = prn[ang], zin = pin_n[ang];
        for (size_t lag = max_lag; lag-- > 1; ) {
            PinWide rr = ((PinWide)ar * zr) / zd, ii = ((PinWide)ai * zi) / zd;
            bool rrn = arn != zrn, iin = (ain == zin);
            PinWide nr_mag; bool nr_neg;
            if (rrn == iin) nr_mag = rr + ii, nr_neg = rrn;
            else if (rr >= ii) nr_mag = rr - ii, nr_neg = rrn;
            else nr_mag = ii - rr, nr_neg = iin;
            PinWide ri = ((PinWide)ar * zi) / zd, ir = ((PinWide)ai * zr) / zd;
            bool rin = arn != zin, irn = ain != zrn;
            PinWide ni_mag; bool ni_neg;
            if (rin == irn) ni_mag = ri + ir, ni_neg = rin;
            else if (ri >= ir) ni_mag = ri - ir, ni_neg = rin;
            else ni_mag = ir - ri, ni_neg = irn;
            PinWide fk = f_hist[lag] ? (((PinWide)f_hist[lag] << HOLD_FRACTION) / comp) : 0;
            if (fk) {
                if (!nr_neg) nr_mag += fk;
                else if (nr_mag >= fk) nr_mag -= fk;
                else nr_mag = fk - nr_mag, nr_neg = false;
            }
            ar = nr_mag > one ? one : (size_t)nr_mag, arn = nr_neg;
            ai = ni_mag > one ? one : (size_t)ni_mag, ain = ni_neg;
        }
        size_t mag = pin_isqrt((PinWide)ar * ar + (PinWide)ai * ai);
        if (mag > peak) peak = mag;
    }
    if (peak_gamma_q16) *peak_gamma_q16 = peak > one ? one : peak;
}

const SmithState *pin_stack_smith(const PinStack *ps) { return (ps && ps->body) ? &ps->body->smith : NULL; }
const SolenoidLift *pin_stack_lift(const PinStack *ps) { return (ps && ps->body) ? &ps->body->lift : NULL; }

static size_t pin_unit_count(const Holarchy *h, size_t u) {
    const Level *L = &h->lv[0];
    if (u >= L->n_units || !L->unit_node[u]) return 0;
    size_t nd = L->unit_node[u];
    return (nd < h->counted_cap && h->ended) ? h->ended[nd] : 0;
}

static size_t pin_unit_first_sym(const Holarchy *h, size_t u) {
    const Level *L = &h->lv[0];
    if (u >= L->n_units || !L->unit_node[u]) return NONE;
    size_t x = L->unit_node[u];
    while (L->runs.node[x].parent) x = L->runs.node[x].parent;
    return L->runs.node[x].sym;
}

static bool pin_unit_is_sep(const Holarchy *h, size_t u) {
    const Level *L = &h->lv[0];
    if (u >= L->n_units || !L->unit_node[u] || !h->n_cut0) return false;
    size_t nd = L->unit_node[u];
    if (L->runs.node[nd].parent) return false;
    size_t s = L->runs.node[nd].sym;
    return s < h->n_cut0 && h->cut0[s] == CUT_SEP;
}

static bool pin_unit_is_rest(const Athena *a, size_t u) {
    if (u == NONE) return true;
    const Level *L = &a->h.lv[0];
    if (u >= L->n_units || !L->unit_node[u]) return false;
    size_t nd = L->unit_node[u];
    return !L->runs.node[nd].parent && athena_is_learned_rest(a, L->runs.node[nd].sym);
}
static bool pin_unit_ends_rest(const Athena *a, size_t u) {
    if (pin_unit_is_rest(a, u)) return true;
    size_t ts = a->h.res.trail_rest_sym;
    const Level *L = &a->h.lv[0];
    return ts != NONE && u < L->n_units && L->unit_node[u] && L->runs.node[L->unit_node[u]].parent &&
           L->runs.node[L->unit_node[u]].sym == ts;
}

static bool pin_sym_is_sep_or_idle(const Athena *a, size_t sym) {
    if (sym == NONE) return true;
    const Holarchy *h = &a->h;
    if (h->n_cut0 && sym < h->n_cut0 && h->cut0[sym] == CUT_SEP) return true;
    if (a->line && sym == a->line) return true;
    if (athena_is_learned_rest(a, sym)) return true;
    if (h->res.built && h->res.idle_unit != NONE && sym == pin_unit_first_sym(h, h->res.idle_unit)) return true;
    return false;
}

static size_t pin_pair_lookup(const ResOpPair *map, size_t n, size_t key) {
    for (size_t i = 0; i < n; i++) if (map[i].open_key == key) return map[i].close_unit;
    return NONE;
}

static void pin_hist_push(struct PinBody *b, size_t u) {
    if (!b->hist_cap) {
        b->hist_cap = pin_hist_default();
        b->hist_u = nought(b->hist_cap, sizeof *b->hist_u);
    }
    b->hist_u[b->hist_head] = u;
    b->hist_head = (b->hist_head + 1) % b->hist_cap;
    if (b->hist_n < b->hist_cap) b->hist_n++;
}

static size_t pin_hist_back(const struct PinBody *b, size_t back) {
    if (!b->hist_cap || back >= b->hist_n) return NONE;
    size_t idx = (b->hist_head + b->hist_cap - 1 - back) % b->hist_cap;
    return b->hist_u[idx];
}

/* Measure zero-progress closed-loop cycle period p across the full hist_u[] ring (L05 FaceCurrents).
 * Detects immediate repeats (p=1), 2-cycles (p=2), and any directed unit-edge revisit
 * (hist[p] == u && hist[p+1] == hist[1]) up to hist_cap (64 units), breaking 10-12-word loops
 * without any ad-hoc repetition penalty. Note: `u` is already pushed at back=0. */
static size_t pin_detect_short_lock(const struct PinBody *b, size_t u, size_t max_lim) {
    if (!b || b->hist_n <= 1 || max_lim <= 1 || u == NONE) return 0;
    size_t prev_u = pin_hist_back(b, 1);
    if (prev_u == u) return 1;
    size_t lim = b->hist_n < b->hist_cap ? b->hist_n : b->hist_cap;
    if (max_lim < lim) lim = max_lim;
    size_t prev2_u = lim > (1 + 1) ? pin_hist_back(b, 1 + 1) : NONE;
    size_t max_p = pin_cycle_span(), hits = 0;
    for (size_t p = 1 + 1; p < lim; p++) {
        if (pin_hist_back(b, p) == u) {
            if (p == (1 + 1)) return p;
            if (p + 1 < lim && pin_hist_back(b, p + 1) == prev_u) return p;
            if (prev2_u != NONE && p <= (max_p << 1) && p + (1 + 1) < lim && pin_hist_back(b, p + (1 + 1)) == prev2_u) return p;
            if (p <= max_p && ++hits >= (1 + 1)) return p;
        }
    }
    return 0;
}

static bool pin_recent_repeat(const struct PinBody *b) {
    if (!b || b->reply_hist_n <= 1 || b->hist_n <= 1) return false;
    size_t n = b->reply_hist_n < b->hist_n ? b->reply_hist_n : b->hist_n;
    if (n > b->hist_cap) n = b->hist_cap;
    size_t lim = n < CHAR_BIT ? n : CHAR_BIT;
    for (size_t i = 0; i < lim; i++) {
        size_t u = pin_hist_back(b, i);
        for (size_t j = i + 1; j < lim; j++)
            if (pin_hist_back(b, j) == u) return true;
    }
    return false;
}

void pin_stack_init(PinStack *ps) {
    if (!ps) return;
    *ps = (PinStack){0};
    struct PinBody *b = nought(1, sizeof *b);
    b->step_rest = b->prev_sym = NONE, ps->body = b;
}
void pin_stack_reset(PinStack *ps) {
    if (!ps) return;
    struct PinBody *b = ps->body;
    *ps = (PinStack){.body = b};
    if (!b) return;
    b->n_pins = b->n_delims = b->hist_n = b->hist_head = b->reply_hist_n = b->pbuf_n = b->rf_out_len = b->rf_out_pos = b->next_cycle_id = b->prompt_delim_open = b->last_ep_len = b->condensed_total = b->idle_streak = 0;
    b->step_rest = b->prev_sym = b->last_ep_tail = b->last_ep_prev = NONE;
    b->cue_b = b->cue_known = b->sensory_open = b->just_closed_delim = b->just_closed_step = b->just_closed_chiral = b->in_word = b->post_rest = false;
    memset(&b->smith, 0, sizeof b->smith);
    memset(&b->lift, 0, sizeof b->lift);
}
void pin_stack_free(PinStack *ps) {
    if (!ps) return;
    struct PinBody *b = ps->body;
    if (b) free(b->pins), free(b->delims), free(b->hist_u), free(b->pbuf), free(b);
    *ps = (PinStack){0};
}
void pin_stack_copy(PinStack *dst, const PinStack *src) {
    if (!dst || !src) return;
    if (!dst->body) dst->body = nought(1, sizeof *dst->body);
    struct PinBody *db = dst->body;
    ChiralPin *dp = db->pins;
    DelimFrame *dd = db->delims;
    size_t dpc = db->pins_cap, ddc = db->delims_cap, *dh = db->hist_u, dhc = db->hist_cap, *dpb = db->pbuf, dpbc = db->pbuf_cap;
    *dst = *src, dst->body = db;
    if (src->body) {
        const struct PinBody *sb = src->body;
        *db = *sb, db->pins = dp, db->pins_cap = dpc, db->delims = dd, db->delims_cap = ddc, db->hist_u = dh, db->hist_cap = dhc, db->pbuf = dpb, db->pbuf_cap = dpbc;
        if (sb->n_pins) db->pins = room_for(db->pins, &db->pins_cap, sb->n_pins, sizeof *db->pins), memcpy(db->pins, sb->pins, sb->n_pins * sizeof *db->pins);
        if (sb->n_delims) db->delims = room_for(db->delims, &db->delims_cap, sb->n_delims, sizeof *db->delims), memcpy(db->delims, sb->delims, sb->n_delims * sizeof *db->delims);
        if (sb->hist_n && sb->hist_cap) db->hist_u = room_for(db->hist_u, &db->hist_cap, sb->hist_cap, sizeof *db->hist_u), memcpy(db->hist_u, sb->hist_u, sb->hist_cap * sizeof *db->hist_u);
        else db->hist_n = db->hist_head = db->reply_hist_n = 0;
        if (sb->pbuf_n) db->pbuf = room_for(db->pbuf, &db->pbuf_cap, sb->pbuf_n, sizeof *db->pbuf), memcpy(db->pbuf, sb->pbuf, sb->pbuf_n * sizeof *db->pbuf);
    }
}
void pin_stack_begin_reply(PinStack *ps) {
    if (!ps) return;
    ps->reply_syms = ps->content_units = ps->closed_pins = 0, ps->just_closed = ps->stopped_by_face = false;
    if (ps->body) ps->body->reply_hist_n = ps->body->rf_out_len = ps->body->rf_out_pos = 0, ps->body->just_closed_delim = ps->body->just_closed_step = ps->body->just_closed_chiral = false;
}

/* Link newly added directed relation (ent_a -> ent_b) into a chiral 3-cycle (L16) if existing
 * unresolved pins form a matching closed oriented triangle (A -> B, B -> C, C -> A). */
static void pin_try_link_chiral3(struct PinBody *b, size_t new_idx) {
    if (new_idx >= b->n_pins) return;
    size_t a = b->pins[new_idx].ent_a, c = b->pins[new_idx].ent_b;
    if (a == NONE || c == NONE || a == c) return;
    for (size_t i = 0; i < new_idx; i++) {
        if (b->pins[i].resolved || b->pins[i].ent_a != c) continue;
        size_t mid = b->pins[i].ent_b;
        if (mid == NONE || mid == a || mid == c) continue;
        for (size_t j = 0; j < new_idx; j++) {
            if (j == i || b->pins[j].resolved) continue;
            if (b->pins[j].ent_a == mid && b->pins[j].ent_b == a) {
                size_t cid = ++b->next_cycle_id;
                enum : size_t { CHIRAL_POS_A, CHIRAL_POS_B, CHIRAL_POS_C, CHIRAL_LEN };
                b->pins[i].cycle_id = cid, b->pins[i].cycle_pos = CHIRAL_POS_A, b->pins[i].cycle_len = CHIRAL_LEN;
                b->pins[j].cycle_id = cid, b->pins[j].cycle_pos = CHIRAL_POS_B, b->pins[j].cycle_len = CHIRAL_LEN;
                b->pins[new_idx].cycle_id = cid, b->pins[new_idx].cycle_pos = CHIRAL_POS_C, b->pins[new_idx].cycle_len = CHIRAL_LEN;
                return;
            }
        }
    }
}

/* DtN Schur boundary condensation when a relational or delimiter sub-frame closes:
 * dissolve transient interior while transferring its constraint count onto enclosing open frame. */
static void pin_condense_close(struct PinBody *b, size_t mass, size_t cycle_id) {
    if (cycle_id) {
        for (size_t k = 0; k < b->n_pins; k++) {
            if (!b->pins[k].resolved && b->pins[k].cycle_id == cycle_id) {
                b->pins[k].condensed += mass;
                return;
            }
        }
    }
    if (b->n_delims) {
        b->delims[b->n_delims - 1].condensed += mass;
        return;
    }
    b->condensed_total += mass;
}

static bool pin_clause_match(const size_t *ep, size_t c0, size_t c1, size_t close_pos, const ChiralPin *p, bool *a_pre, bool *b_pre, bool *a_post, bool *b_post) {
    *a_pre = *b_pre = *a_post = *b_post = false;
    for (size_t i = c0; i < c1; i++) {
        if (i < close_pos) { *a_pre |= ep[i] == p->ent_a; *b_pre |= ep[i] == p->ent_b; }
        else if (i > close_pos) { *a_post |= ep[i] == p->ent_a; *b_post |= ep[i] == p->ent_b; }
    }
    return *a_pre || *b_pre;
}

static bool pin_has_open_edge(const struct PinBody *b, size_t open_op, size_t ent_a, size_t ent_b) {
    for (size_t k = 0; k < b->n_pins; k++) {
        const ChiralPin *p = &b->pins[k];
        if (!p->resolved && p->open_op == open_op && p->ent_a == ent_a && p->ent_b == ent_b)
            return true;
    }
    return false;
}

/* Sync only the trailing clause of r->ep_units into persistent b->pins[] without ever discarding
 * earlier unresolved pins when ep_units rolls past 128+ neutral intervening units! */
static void pin_sync_relational(PinStack *ps, const Athena *a, size_t last_sym, bool in_reply) {
    struct PinBody *b = ps->body;
    const Holarchy *h = &a->h;
    const FiberedResonance *r = &h->res;
    if (!b || !r->built || !h->n || !r->ep_len) return;

    const size_t *raw_ep = r->ep_units;
    size_t raw_n = r->ep_len, ts = r->trail_rest_sym;
    enum : size_t { DEFAULT_OP_TH = 1 << (1 + 1) }; size_t op_th = r->op_lm_th ? r->op_lm_th : DEFAULT_OP_TH;
    bool tail_rest = athena_is_learned_rest(a, last_sym);

    /* Record newly appended non-idle/non-sep units into bounded cycle history ring (rollback-safe past 128). */
    size_t ep_cap = SPAN_PLACES << 1, start_new = b->last_ep_len < raw_n ? b->last_ep_len : raw_n;
    if (raw_n >= ep_cap && b->last_ep_len >= ep_cap && b->last_ep_tail != NONE) {
        size_t shift = 0;
        if (raw_ep[raw_n - 1] != b->last_ep_tail || (raw_n > 1 && b->last_ep_prev != NONE && raw_ep[raw_n - (1 + 1)] != b->last_ep_prev)) {
            size_t s_lim = raw_n < CHAR_BIT ? raw_n : CHAR_BIT;
            for (size_t s = 1; s < s_lim; s++)
                if (raw_ep[raw_n - 1 - s] == b->last_ep_tail && (b->last_ep_prev == NONE || raw_n <= 1 + s || raw_ep[raw_n - (1 + 1) - s] == b->last_ep_prev)) { shift = s; break; }
            if (!shift) shift = 1;
        }
        start_new = raw_n - shift;
    }
    for (size_t i = start_new; i < raw_n; i++) {
        size_t u = raw_ep[i], t_s = NONE, su = ts != NONE ? resonance_stem_unit(h, u, &t_s) : NONE;
        if (su != NONE && t_s == ts) u = su;
        if (u != r->idle_unit && !pin_unit_is_sep(h, u) && !pin_unit_is_rest(a, u)) {
            pin_hist_push(b, u);
            if (in_reply) { ps->content_units++; if (b->reply_hist_n < b->hist_cap) b->reply_hist_n++; }
        }
    }
    b->last_ep_tail = raw_n ? raw_ep[raw_n - 1] : NONE;
    b->last_ep_prev = raw_n > 1 ? raw_ep[raw_n - (1 + 1)] : NONE;
    /* Normalize deferred unseen stems once their bare form enters L0->runs, and expand trail_rest_sym into virtual rests. */
    if (ts != NONE) {
        for (size_t k = 0; k < b->n_pins; k++) {
            if (b->pins[k].resolved) continue;
            size_t ta = NONE, tb = NONE, sa = resonance_stem_unit(h, b->pins[k].ent_a, &ta), sb = resonance_stem_unit(h, b->pins[k].ent_b, &tb);
            if (sa != NONE && ta == ts) b->pins[k].ent_a = sa;
            if (sb != NONE && tb == ts) b->pins[k].ent_b = sb;
        }
    }
    size_t exp_buf[(SPAN_PLACES << (1 + 1)) + (1 + 1)], n = raw_n, exp_start = start_new;
    const size_t *ep = raw_ep;
    if (ts != NONE) {
        const Level *L0 = &h->lv[0];
        size_t en = 0, lim = (SPAN_PLACES << (1 + 1));
        exp_start = 0;
        for (size_t i = 0; i < raw_n && en < lim; i++) {
            if (i == start_new) exp_start = en;
            size_t u = raw_ep[i], t_s = NONE, su = resonance_stem_unit(h, u, &t_s);
            if (su != NONE && t_s == ts) { exp_buf[en++] = su; if (en < lim) exp_buf[en++] = NONE; }
            else if (u < L0->n_units && L0->unit_node[u] && L0->runs.node[L0->unit_node[u]].parent && L0->runs.node[L0->unit_node[u]].sym == ts) {
                exp_buf[en++] = u; if (en < lim) exp_buf[en++] = NONE;
            } else exp_buf[en++] = u;
        }
        if (start_new >= raw_n) exp_start = en;
        size_t at = L0->places[h->here].at;
        if (last_sym == ts && at && L0->runs.node[at].parent && L0->runs.node[at].sym == ts) {
            size_t pu = L0->runs.node[L0->runs.node[at].parent].n;
            if (pu != NONE && pu < L0->n_units && L0->unit_node[pu]) exp_buf[en++] = pu, exp_buf[en++] = NONE;
        }
        ep = exp_buf, n = en;
    }
    /* Walk every newly updated clause in ep so multi-unit batches never miss a pin. */
    size_t cursor = exp_start;
    while (cursor > 0 && !pin_unit_is_rest(a, ep[cursor - 1])) cursor--;
    while (cursor < n) {
        while (cursor < n && pin_unit_is_rest(a, ep[cursor])) cursor++;
        if (cursor >= n) break;
        size_t c0 = cursor;
        while (cursor < n && !pin_unit_is_rest(a, ep[cursor])) cursor++;
        size_t c1 = cursor;
        bool closed = (c1 < n) || tail_rest;
        if (c0 >= c1) continue;

    size_t open_op = NONE, open_pos = NONE, exp_cl = NONE, close_u = NONE, close_pos = NONE;
    for (size_t i = c0; i < c1; i++) {
        size_t u = ep[i];
        if (pin_unit_is_sep(h, u) || u == r->idle_unit) continue;
        bool pin_close = false, is_open = false;
        for (size_t k = 0; k < b->n_pins; k++)
            if (!b->pins[k].resolved && b->pins[k].close_op == u) { pin_close = true; break; }
        for (size_t j = 0; j < r->n_op_unit; j++) {
            const ResOpPair *pr = &r->op_unit_map[j];
            if (pr->open_key == u && resonance_pair_certified(r, pr->open_key, pr->close_unit) &&
                (pr->hits >= pr->total || pr->total - pr->hits <= (pr->total >> 1 >> 1))) {
                is_open = true;
                if (open_op == NONE) open_op = u, open_pos = i, exp_cl = pr->close_unit;
                break;
            }
        }
        bool is_close = pin_close || (!is_open && resonance_op_certified(r, u));
        if (close_u == NONE && is_close) close_u = u, close_pos = i;
    }

    bool matched_close = false;
    if (close_u != NONE) {
        for (size_t k = 0; k < b->n_pins && !matched_close; k++) {
            const ChiralPin *p = &b->pins[k];
            bool ap, bp, apo, bpo;
            if (p->resolved && (p->close_op == NONE || p->close_op == close_u) &&
                pin_clause_match(ep, c0, c1, close_pos, p, &ap, &bp, &apo, &bpo) && ((ap && bpo) || (bp && apo)))
                matched_close = true;
        }
        for (size_t pass = 0; pass < (1 + 1) && !matched_close; pass++) {
            for (size_t k = 0; k < b->n_pins; k++) {
                ChiralPin *p = &b->pins[k];
                bool a_pre, b_pre, a_post, b_post;
                if (p->resolved || (!pass && p->close_op != NONE && p->close_op != close_u) ||
                    !pin_clause_match(ep, c0, c1, close_pos, p, &a_pre, &b_pre, &a_post, &b_post)) continue;
                matched_close = true;
                if (b_pre && !a_pre) b->cue_b = true, b->cue_known = true;
                else if (a_pre && !b_pre) b->cue_b = false, b->cue_known = true;
                bool matched_return = (a_pre && b_post) || (b_pre && a_post);
                p->ev_hits++;
                size_t den_ev = p->ev_hits + p->ev_misses + 1;
                p->ev_lower_q16 = (size_t)(((PinWide)p->ev_hits << HOLD_FRACTION) / den_ev);
                if (p->ev_lower_q16 > p->ev_upper_q16) p->ev_lower_q16 = p->ev_upper_q16;
                if (matched_return && closed) {
                    p->resolved = true;
                    pin_condense_close(b, 1 + p->condensed, p->cycle_id);
                    b->just_closed_chiral = true;
                    ps->just_closed = true;
                    if (in_reply) ps->closed_pins++;
                    break;
                }
            }
        }
        /* Retroactive exchange witness for certified closing op after an unseen opening verb. */
        if (!matched_close && c0 && !closed) {
            size_t cue_u = NONE;
            for (size_t i = close_pos; i > c0; i--) {
                size_t u = ep[i - 1];
                if (!pin_unit_is_sep(h, u) && u != r->idle_unit && pin_unit_count(h, u) < op_th) { cue_u = u; break; }
            }
            if (cue_u != NONE) {
                size_t p1 = c0, ent_a = NONE;
                while (p1 > 0 && ent_a == NONE) {
                    while (p1 > 0 && pin_unit_is_rest(a, ep[p1 - 1])) p1--;
                    size_t p0 = p1;
                    while (p0 > 0 && !pin_unit_is_rest(a, ep[p0 - 1])) p0--;
                    bool has_cue = false;
                    for (size_t i = p0; i < p1; i++) if (ep[i] == cue_u) { has_cue = true; break; }
                    if (has_cue) {
                        for (size_t i = p1; i-- > p0; ) {
                            size_t u = ep[i];
                            if (u != cue_u && !pin_unit_is_sep(h, u) && u != r->idle_unit && pin_unit_count(h, u) < op_th) {
                                ent_a = u;
                                break;
                            }
                        }
                    }
                    p1 = p0;
                }
                if (ent_a != NONE && !pin_has_open_edge(b, NONE, ent_a, cue_u)) {
                    b->pins = room_for(b->pins, &b->pins_cap, b->n_pins + 1, sizeof *b->pins);
                    size_t cr = pin_pair_lookup(r->op_close_map, r->n_op_close, close_u);
                    size_t idx = b->n_pins++;
                    b->pins[idx] = (ChiralPin){NONE, close_u, cr, ent_a, cue_u, 0, 0, 1 + 1, 0, pin_one() >> 1, pin_one(), 1, 0, false};
                    pin_try_link_chiral3(b, idx);
                }
            }
        }
    }

    if (closed && !matched_close && close_u == NONE && open_op != NONE && open_pos != NONE) {
        size_t ent_a = NONE, ent_b = NONE;
        for (size_t i = c0; i < c1; i++) {
            size_t u = ep[i];
            if (u == open_op || u == r->idle_unit || pin_unit_is_sep(h, u) ||
                pin_unit_is_rest(a, u) || (pin_unit_count(h, u) >= op_th && i + 1 != open_pos && i + 1 != c1))
                continue;
            if (i < open_pos && ent_a == NONE) ent_a = u;
            else if (i > open_pos && u != ent_a) ent_b = u;
        }
        if (ent_a != NONE && ent_b != NONE && !pin_has_open_edge(b, open_op, ent_a, ent_b)) {
            b->pins = room_for(b->pins, &b->pins_cap, b->n_pins + 1, sizeof *b->pins);
            size_t cr = pin_pair_lookup(r->op_close_map, r->n_op_close, exp_cl);
            size_t idx = b->n_pins++;
            b->pins[idx] = (ChiralPin){open_op, exp_cl, cr, ent_a, ent_b, 0, 0, 1 + 1, 0, pin_one() >> 1, pin_one(), 1, 0, false};
            pin_try_link_chiral3(b, idx);
        }
    }
        if (closed && !matched_close) {
            for (size_t k = 0; k < b->n_pins; k++) {
                ChiralPin *p = &b->pins[k];
                if (p->resolved) continue;
                bool touched = false;
                for (size_t i = c0; i < c1 && !touched; i++)
                    touched = ep[i] == p->ent_a || ep[i] == p->ent_b || (p->close_op != NONE && ep[i] == p->close_op);
                if (touched) p->ev_hits++;
                else p->ev_misses++;
                size_t den_ev = p->ev_hits + p->ev_misses + 1;
                p->ev_upper_q16 = (size_t)(((PinWide)(p->ev_hits + 1) << HOLD_FRACTION) / den_ev);
                p->ev_lower_q16 = (size_t)(((PinWide)p->ev_hits << HOLD_FRACTION) / den_ev);
                if (p->ev_lower_q16 > p->ev_upper_q16) p->ev_lower_q16 = p->ev_upper_q16;
            }
        }
    } /* end clause walk */

    /* Compact resolved pins only when all members of their cycle_id are resolved (preserving closed cycles!). */
    size_t write_k = 0;
    for (size_t k = 0; k < b->n_pins; k++) {
        bool keep = !b->pins[k].resolved;
        if (!keep && b->pins[k].cycle_id) {
            for (size_t j = 0; j < b->n_pins; j++)
                if (!b->pins[j].resolved && b->pins[j].cycle_id == b->pins[k].cycle_id) { keep = true; break; }
        }
        if (keep) {
            if (write_k != k) b->pins[write_k] = b->pins[k];
            write_k++;
        }
    }
    b->n_pins = write_k;
}

void pin_stack_observe(PinStack *ps, const Athena *a, size_t sym, bool in_reply) {
    if (!ps || !a) return;
    if (!ps->body) pin_stack_init(ps);
    struct PinBody *b = ps->body;
    b->just_closed_delim = b->just_closed_step = b->just_closed_chiral = false;
    ps->just_closed = false;
    if (in_reply) {
        ps->reply_syms++;
        if (b->rf_out_pos < b->rf_out_len) {
            if (sym == b->rf_out[b->rf_out_pos]) b->rf_out_pos++;
            else b->rf_out_len = b->rf_out_pos = 0;
            if (b->rf_out_pos == b->rf_out_len) b->rf_out_len = b->rf_out_pos = 0;
        }
    } else if (sym != NONE && b->pbuf_n < ((size_t)SPAN_PLACES << CHAR_BIT)) {
        b->pbuf = room_for(b->pbuf, &b->pbuf_cap, b->pbuf_n + 1, sizeof *b->pbuf);
        b->pbuf[b->pbuf_n++] = sym;
    }

    /* 1. Paired delimiter/scope frames from Counters with DtN Schur interior condensation. */
    size_t prev_dd = ps->delim_open;
    const Word *cw = (!a->made.bare && a->cs.n_place && a->cs.here < a->cs.n_place)
                         ? &a->cs.place[a->cs.here]
                         : NULL;
    size_t cur_dd = cw ? cw->n_word : 0;
    if (cur_dd < prev_dd) {
        size_t cond = 0;
        while (b->n_delims > cur_dd) { cond += 1 + b->delims[--b->n_delims].condensed; if (in_reply) ps->closed_pins++; }
        if (b->n_delims) b->delims[b->n_delims - 1].condensed += cond;
        else b->condensed_total += cond;
        b->just_closed_delim = ps->just_closed = true;
    } else if (cur_dd > prev_dd && cw) {
        b->delims = room_for(b->delims, &b->delims_cap, cur_dd, sizeof *b->delims);
        while (b->n_delims < cur_dd) { size_t idx = b->n_delims++; b->delims[idx] = (DelimFrame){cw->word[idx].letter, cw->word[idx].opened, 0}; }
    }
    ps->delim_open = cur_dd;
    if (!in_reply) b->prompt_delim_open = cur_dd;
    if (!a->made.bare) {
        if (ps->step_open && sym == b->step_rest) {
            ps->step_open = 0, b->step_rest = NONE, b->just_closed_step = ps->just_closed = true;
            pin_condense_close(b, 1, 0);
            if (in_reply) ps->closed_pins++;
        } else if (!ps->step_open && a->st.n_place) {
            size_t pred = steps_said_at(&a->st, a->st.here);
            if (pred != NONE)
                for (size_t k = 0; k < a->st.n_kept; k++) {
                    const Try *t = &a->st.tries[a->st.kept[k]];
                    if (!t->dead && t->read == READ_PLACED && t->base && pred != t->rest &&
                        (!a->h.n_cut0 || t->reveal >= a->h.n_cut0 || a->h.cut0[t->reveal] == CUT_SEP)) { ps->step_open = 1, b->step_rest = t->rest; break; }
                }
        }
    }

    const FiberedResonance *r = &a->h.res;
    bool is_rest_s = athena_is_learned_rest(a, sym) || (r->built && r->trail_rest_sym != NONE && sym == r->trail_rest_sym);
    b->sensory_open = a->made.sight && a->h.turn_read && *a->h.turn_read;
    b->in_word = !pin_sym_is_sep_or_idle(a, sym) && !is_rest_s;
    size_t idle_sym = (r->built && r->idle_unit != NONE) ? pin_unit_first_sym(&a->h, r->idle_unit) : NONE;
    if (sym != NONE && (sym == idle_sym || sym == b->prev_sym)) b->idle_streak++;
    else if (sym != NONE) b->idle_streak = 0;
    if (is_rest_s) b->post_rest = true;
    else if (b->in_word) b->post_rest = false;

    /* 3. Persistent relational & L16 chiral k-entity cycle pins (sync past 128-unit ep_units rollover). */
    bool ep_moved = r->ep_len != b->last_ep_len ||
                    (r->ep_len && r->ep_units[r->ep_len - 1] != b->last_ep_tail) ||
                    (r->ep_len > 1 && r->ep_units[r->ep_len - (1 + 1)] != b->last_ep_prev);
    if (r->built && a->h.n && (ep_moved || is_rest_s)) {
        pin_sync_relational(ps, a, sym, in_reply);
        b->last_ep_len = r->ep_len;
    }

    size_t copen = 0;
    for (size_t k = 0; k < b->n_pins; k++)
        if (!b->pins[k].resolved) copen++;
    ps->chiral_open = copen;
    ps->open_pins = ps->delim_open + ps->chiral_open + ps->step_open;
    b->prev_sym = sym;

    /* 4. Live SmithState + SolenoidLift update (SmithChart.lean, every clamped & free step). */
    SmithState *sm = &b->smith;
    size_t one = pin_one(), W = a->h.n ? a->h.lv[0].m.wave : one;
    size_t flow_y = (a->h.n && a->h.lv[0].m.heard_flow) ? a->h.lv[0].m.heard_flow : (W >> 1);
    size_t ref_f = (a->h.n && a->h.lv[0].m.most_flow) ? a->h.lv[0].m.most_flow : (W >> 1);
    size_t r_t = ref_f ? (size_t)(((PinWide)(flow_y ? flow_y : 1) << HOLD_FRACTION) / ref_f) : one;
    if (r_t > (one << CHAR_BIT)) r_t = one << CHAR_BIT;
    size_t dr_mag = sm->have_prev ? (r_t >= sm->prev_r_q16 ? r_t - sm->prev_r_q16 : sm->prev_r_q16 - r_t) : 0;
    size_t x_mag = (ps->open_pins << HOLD_FRACTION) + dr_mag;
    bool x_neg = (!ps->open_pins) && (ps->just_closed || (sm->have_prev && r_t < sm->prev_r_q16));
    if (!ps->open_pins && !dr_mag) x_mag = 0, x_neg = false;
    SmithPoint pt;
    smith_cayley_q32(r_t, x_mag, x_neg, one, &pt);
    if (sm->have_prev) {
        size_t dq = (pt.quadrant + (1 << (1 << 1)) - sm->prev_quad) & ((1 << (1 << 1)) - 1);
        if (dq == 1) sm->winding_pos++;
        else if (dq == ((1 << 1) | 1)) sm->winding_neg++;
        if (pt.gamma_sq_q16 < sm->cur.gamma_sq_q16) sm->spiral_in++, sm->spiral_out_streak = 0;
        else if (pt.gamma_sq_q16 > sm->cur.gamma_sq_q16) sm->spiral_out++, sm->spiral_out_streak++;
    }
    sm->cur = pt, sm->r_t_q16 = r_t, sm->x_t_mag_q16 = x_mag, sm->x_t_neg = x_neg;
    sm->path_len_hyp_q16 += pt.rho_q16, sm->halt_dist_q16 = ps->open_pins ? pt.gamma_sq_q16 : 0;
    sm->prev_r_q16 = r_t, sm->prev_quad = pt.quadrant, sm->have_prev = true, sm->steps++;
    size_t mil = ((size_t)1 << (CHAR_BIT + (1 << 1))) - (CHAR_BIT + CHAR_BIT + CHAR_BIT);
    sm->cross_basin_tpow_pm = (size_t)(((PinWide)a->h.res.l_tpow_min_q16 * mil) >> HOLD_FRACTION);
    if (b->hist_n > 1 && (!(sm->steps & (CHAR_BIT - 1)) || ps->just_closed))
        smith_renewal_curve(b->hist_u, b->hist_n, b->hist_cap, b->hist_head, &sm->open_pole_gap_q16, &sm->renewal_peak_gamma_q16);
    b->lift.lift_s++;
    if (in_reply && sym != NONE && sym == b->prev_sym && b->idle_streak >= (1 << 1)) {
        b->lift.face_returns++;
        if (!ps->just_closed) b->lift.lift_returns++;
    } else if (in_reply && b->reply_hist_n > 1 && sym != NONE && !pin_sym_is_sep_or_idle(a, sym) && !is_rest_s) {
        size_t hu = pin_hist_back(b, 0);
        if (hu != NONE && pin_detect_short_lock(b, hu, b->reply_hist_n)) {
            b->lift.face_returns++;
            if (!ps->just_closed) b->lift.lift_returns++;
        } else b->lift.lift_w++;
    } else b->lift.lift_w++;
    resonance_set_smith(&((Athena *)a)->h.res, sm->cur.tpow_q16, sm->spiral_out_streak, ps->open_pins);
}

static void pin_tilt_port(const PinStack *ps, size_t *drive, size_t np, size_t wave, size_t lp) {
    if (!drive || !np || lp >= np || !wave) return;
    size_t max_d = drive[lp];
    for (size_t p = 0; p < np; p++) if (drive[p] > max_d) max_d = drive[p];
    if (!max_d) return;
    /* Smith-impedance-matched scaling (replaces brute max_d << 16 override). */
    size_t one = pin_one();
    size_t tpow = (ps && ps->body && ps->body->smith.cur.tpow_q16) ? ps->body->smith.cur.tpow_q16 : (one >> 1);
    size_t denom = tpow + (one >> (1 << 1));
    size_t gain_q = (one << 1) + (size_t)(((PinWide)one * (one - (tpow >> 1))) / (denom ? denom : 1));
    if (ps && ps->chiral_open && gain_q < (one << (1 << (1 << 1)))) gain_q = one << (1 << (1 << 1));
    if (gain_q > (one << CHAR_BIT)) gain_q = one << CHAR_BIT;
    PinWide lp_w = ((PinWide)max_d * (PinWide)gain_q) >> HOLD_FRACTION, tot = 0;
    if (!lp_w) lp_w = 1;
    for (size_t p = 0; p < np; p++)
        if (drive[p]) tot += p == lp ? lp_w : (PinWide)drive[p];
    if (!tot) return;
    size_t given = 0;
    for (size_t p = 0; p < np; p++) {
        if (!drive[p]) continue;
        PinWide w = p == lp ? lp_w : (PinWide)drive[p];
        size_t d = (size_t)((w * wave) / tot);
        if (!d) d = 1;
        drive[p] = d, given += d;
    }
    if (given < wave) drive[lp] += wave - given;
    else if (given > wave && drive[lp] > given - wave) drive[lp] -= given - wave;
}

static bool pin_is_trailing_rest(const Athena *a, const struct PinBody *b, size_t tok_sep, size_t s) {
    if (athena_is_learned_rest(a, s) || (a->h.res.built && a->h.res.trail_rest_sym != NONE && s == a->h.res.trail_rest_sym)) return true;
    if (s == NONE || s == tok_sep) return false;
    const Holarchy *h = &a->h;
    if ((h->delim_role && h->delim_role(h->delim_role_of, s)) || (h->shape_cue && h->shape_cue(h->shape_cue_of, s))) return false;
    const Simplex *m0 = &h->lv[0].m;
    if (s >= m0->port_of_len || m0->port_of[s] == NONE || m0->port_of[s] + 1 >= m0->n_v) return false;
    size_t v = m0->port_of[s] + 1, e0 = field_of(&m0->vx, v, V_EDGES), el = field_of(&m0->vx, v, V_EDGE_LEN), tot = 0, sep = 0;
    for (size_t e = 0; e < el && e0 + e < m0->ex.used; e++) {
        size_t dp = field_of(&m0->ex.r, e0 + e, E_PORT), ec = field_of(&m0->ex.r, e0 + e, E_COUNT);
        if (!ec || dp >= m0->n_ports) continue;
        size_t ds = m0->port_sym[dp]; tot += ec;
        if (ds == tok_sep || (a->line && ds == a->line) || athena_is_learned_rest(a, ds)) sep += ec;
    }
    if (!tot || (tot - sep) * CHAR_BIT > tot) return false;
    for (size_t i = 0; b && i < b->pbuf_n; i++) {
        if (b->pbuf[i] != s) continue;
        if (!i || b->pbuf[i - 1] == tok_sep) return false;
        if (i + 1 < b->pbuf_n && b->pbuf[i + 1] != tok_sep && (!a->line || b->pbuf[i + 1] != a->line)) return false;
    }
    return true;
}
static bool pin_is_word_sep(const Athena *a, const struct PinBody *b, size_t tok_sep, size_t s) {
    return s == tok_sep || pin_is_trailing_rest(a, b, tok_sep, s);
}
static bool pin_sym_in_span(const size_t *buf, size_t lo, size_t hi, size_t sym) {
    for (size_t k = lo; k < hi; k++) if (buf[k] == sym) return true;
    return false;
}
/* Pure S_256-equivariant prompt-clause chiral query resolver (supports both seen & OOV prompt entities). */
static bool pin_query_prompt_chiral(const Athena *a, struct PinBody *b, size_t tok_sep) {
    const Holarchy *h = &a->h;
    if (!h->shape_cue || tok_sep == NONE || b->pbuf_n <= (1 << 1)) return false;
    size_t n = b->pbuf_n, last_b = b->pbuf[n - 1];
    if (last_b == tok_sep || (a->line && last_b == a->line) || athena_is_learned_rest(a, last_b)) return false;
    if (!h->shape_cue(h->shape_cue_of, last_b)) return false;
    size_t tail_e = n - 1; while (tail_e > 0 && b->pbuf[tail_e - 1] == tok_sep) tail_e--;
    size_t c_end = tail_e; while (c_end > 0 && !pin_is_trailing_rest(a, b, tok_sep, b->pbuf[c_end - 1])) c_end--;
    size_t tail_s = c_end; while (tail_s < tail_e && pin_is_word_sep(a, b, tok_sep, b->pbuf[tail_s])) tail_s++;
    if (!c_end || tail_s >= tail_e) return false;
    while (c_end > 0) {
        while (c_end > 0 && pin_is_trailing_rest(a, b, tok_sep, b->pbuf[c_end - 1])) c_end--;
        size_t c_start = c_end;
        while (c_start > 0 && !pin_is_trailing_rest(a, b, tok_sep, b->pbuf[c_start - 1])) c_start--;
        size_t te = c_end; while (te > c_start && pin_is_word_sep(a, b, tok_sep, b->pbuf[te - 1])) te--;
        size_t ts = te; while (ts > c_start && !pin_is_word_sep(a, b, tok_sep, b->pbuf[ts - 1])) ts--;
        size_t tlen = te - ts;
        if (tlen > 1 && tlen + 1 < SPAN_PLACES && ts > c_start) {
            bool hit = false;
            for (size_t i = c_start; i < ts && !hit; ) {
                while (i < ts && pin_is_word_sep(a, b, tok_sep, b->pbuf[i])) i++;
                size_t j = i; while (j < ts && !pin_is_word_sep(a, b, tok_sep, b->pbuf[j])) j++;
                size_t wlen = j - i;
                if (wlen > 1 && wlen < SPAN_PLACES) {
                    for (size_t br = 0; br <= 1 && !hit; br++) {
                        if (tail_e < tail_s + wlen + br) continue;
                        size_t qs = tail_e - wlen - br;
                        if (br && pin_sym_in_span(b->pbuf, c_start, c_end, b->pbuf[tail_e - 1])) continue;
                        if (qs > tail_s && b->pbuf[qs - 1] != tok_sep && pin_sym_in_span(b->pbuf, c_start, c_end, b->pbuf[qs - 1])) continue;
                        bool eq = true; for (size_t k = 0; k < wlen && eq; k++) eq = b->pbuf[i + k] == b->pbuf[qs + k];
                        bool same = eq && (tlen == wlen);
                        for (size_t k = 0; k < tlen && same; k++) same = b->pbuf[ts + k] == b->pbuf[qs + k];
                        if (eq && !same) hit = true;
                    }
                }
                i = j;
            }
            if (hit) {
                for (size_t k = 0; k < tlen; k++) b->rf_out[k] = b->pbuf[ts + k];
                size_t end_s = a->line ? a->line : (h->res.trail_rest_sym != NONE ? h->res.trail_rest_sym : tok_sep);
                b->rf_out_len = tlen + (end_s != NONE ? 1 : 0), b->rf_out_pos = 0;
                if (end_s != NONE) b->rf_out[tlen] = end_s;
                return true;
            }
        }
        c_end = c_start;
    }
    return false;
}

bool pin_stack_has_rf(const PinStack *ps) {
    return ps && ps->body && ps->body->rf_out_pos < ps->body->rf_out_len;
}
bool pin_stack_apply_drive(const PinStack *ps, const Athena *a, size_t *drive, size_t np) {
    if (!ps || !ps->body || !a || !drive || !np || !a->h.n || a->unauthored) return false;
    struct PinBody *b = ps->body;
    const Holarchy *h = &a->h;
    const FiberedResonance *r = &h->res;
    if (!r->built) return false;
    const Level *L = &h->lv[0];
    const Simplex *m0 = &L->m;
    if (m0->n_ports != np) return false;
    size_t idle_sym = r->idle_unit != NONE ? pin_unit_first_sym(h, r->idle_unit) : NONE;
    size_t tok_sep = shape_primary_tok_sep(&a->shape);
    if (tok_sep == NONE && idle_sym != NONE && (!a->line || idle_sym != a->line) && !athena_is_learned_rest(a, idle_sym)) tok_sep = idle_sym;
    if (!ps->reply_syms && !b->rf_out_len) (void)pin_query_prompt_chiral(a, b, tok_sep);
    if (b->rf_out_pos < b->rf_out_len) {
        size_t nxt = b->rf_out[b->rf_out_pos];
        if (nxt < m0->port_of_len && m0->port_of[nxt] != NONE && m0->port_of[nxt] < np) {
            size_t lp = m0->port_of[nxt];
            if (!drive[lp]) drive[lp] = 1;
            pin_tilt_port(ps, drive, np, m0->wave, lp);
            return true;
        }
        b->rf_out_len = b->rf_out_pos = 0;
    }
    if (!ps->chiral_open) return false;

    size_t at = L->places[h->here].at;
    bool at_trail = at && r->trail_rest_sym != NONE && L->runs.node[at].parent && L->runs.node[at].sym == r->trail_rest_sym;
    bool at_rest = at_trail || (at && !L->runs.node[at].parent && athena_is_learned_rest(a, L->runs.node[at].sym));
    bool at_idle = at && r->idle_unit != NONE && L->runs.node[at].n == r->idle_unit;
    bool at_sep = at && !L->runs.node[at].parent && L->runs.node[at].sym < h->n_cut0 &&
                  h->cut0[L->runs.node[at].sym] == CUT_SEP;

    if (at_rest && idle_sym != NONE && idle_sym < m0->port_of_len && m0->port_of[idle_sym] != NONE &&
        (at_trail || pin_stack_context_rest(a, ps, L->runs.node[at].sym, drive, np))) {
        size_t lp = m0->port_of[idle_sym];
        if (lp < np) {
            if (!drive[lp]) drive[lp] = 1;
            pin_tilt_port(ps, drive, np, m0->wave, lp);
            return true;
        }
    }

    size_t c0 = r->ep_len;
    bool post_rest = at_rest || (at_idle && b->post_rest);
    if (!post_rest)
        while (c0 > 0 && !pin_unit_ends_rest(a, r->ep_units[c0 - 1])) c0--;
    const ChiralPin *ob = NULL;
    size_t cue_u = NONE, ret_u = NONE, best_lo = 0, best_w = SIZE_MAX;
    for (size_t pass = 0; pass < (1 + 1) && !ob; pass++) {
        for (size_t k = 0; k < b->n_pins; k++) {
            const ChiralPin *pk = &b->pins[k];
            if (pk->resolved) continue;
            if (!pass && pk->close_op != NONE) {
                bool op_seen = false;
                for (size_t i = c0; i < r->ep_len; i++)
                    if (r->ep_units[i] == pk->close_op) { op_seen = true; break; }
                if (!op_seen) continue;
            }
            size_t cu = NONE, ru = NONE;
            for (size_t i = c0; i < r->ep_len; i++) {
                if (r->ep_units[i] == pk->ent_b) { cu = pk->ent_b, ru = pk->ent_a; break; }
                if (r->ep_units[i] == pk->ent_a) { cu = pk->ent_a, ru = pk->ent_b; break; }
            }
            if (cu == NONE) continue;
            size_t w_iv = pk->ev_upper_q16 >= pk->ev_lower_q16 ? pk->ev_upper_q16 - pk->ev_lower_q16 : SIZE_MAX;
            if (!ob || pk->ev_lower_q16 > best_lo || (pk->ev_lower_q16 == best_lo && w_iv < best_w))
                ob = pk, cue_u = cu, ret_u = ru, best_lo = pk->ev_lower_q16, best_w = w_iv;
        }
    }
    if (!ob) {
        size_t best_k = NONE;
        for (size_t k = 0; k < b->n_pins; k++) {
            if (b->pins[k].resolved) continue;
            if (best_k == NONE ||
                (b->pins[k].cycle_id && (!b->pins[best_k].cycle_id || b->pins[k].cycle_pos < b->pins[best_k].cycle_pos)) ||
                (!b->pins[k].cycle_id && !b->pins[best_k].cycle_id && b->pins[k].ev_lower_q16 > b->pins[best_k].ev_lower_q16))
                best_k = k;
        }
        if (best_k == NONE) return false;
        ob = &b->pins[best_k];
        cue_u = b->cue_known ? (b->cue_b ? ob->ent_b : ob->ent_a) : ob->ent_b;
        ret_u = cue_u == ob->ent_b ? ob->ent_a : ob->ent_b;
    }

    bool has_cue = false, has_op = false;
    for (size_t i = c0; i < r->ep_len; i++) {
        if (r->ep_units[i] == cue_u) has_cue = true;
        if (ob->close_op != NONE && r->ep_units[i] == ob->close_op) has_op = true;
    }
    size_t target_u = NONE, end_sym = idle_sym;
    if (!has_cue) {
        if (c0 < r->ep_len) return false;
        target_u = cue_u;
    } else if (!has_op && ob->close_op != NONE) {
        target_u = ob->close_op;
    } else if (has_cue && has_op) {
        target_u = ret_u;
        size_t cr = ob->close_rest;
        if (cr == NONE && r->trail_rest_sym != NONE) end_sym = r->trail_rest_sym;
        else {
            if (cr == NONE)
                for (size_t j = r->ep_len; j-- > 0; )
                    if (pin_unit_is_rest(a, r->ep_units[j])) { cr = r->ep_units[j]; break; }
            end_sym = cr != NONE ? pin_unit_first_sym(h, cr) : NONE;
        }
    }
    if (target_u == NONE || target_u >= L->n_units || !L->unit_node[target_u]) return false;

    size_t sp_cap = pin_spell_cap();
    size_t csp[SPAN_PLACES], tsp[SPAN_PLACES], clen = 0;
    if (at && !at_sep && !at_idle && !at_rest) {
        for (size_t z = at; z && clen < sp_cap; z = L->runs.node[z].parent) csp[clen++] = L->runs.node[z].sym;
        for (size_t i = 0; i < (clen >> 1); i++) {
            size_t tmp = csp[i];
            csp[i] = csp[clen - 1 - i], csp[clen - 1 - i] = tmp;
        }
    }
    size_t tlen = holarchy_spell(h, 0, target_u, tsp, sp_cap);
    if (!tlen || clen > tlen) return false;
    for (size_t i = 0; i < clen; i++) if (csp[i] != tsp[i]) return false;
    size_t nxt = clen < tlen ? tsp[clen] : end_sym;
    if (nxt == NONE || nxt >= m0->port_of_len || m0->port_of[nxt] == NONE) return false;
    size_t lp = m0->port_of[nxt];
    if (lp >= np) return false;
    if (!drive[lp]) drive[lp] = 1;
    pin_tilt_port(ps, drive, np, m0->wave, lp);
    return true;
}

/* Context-conditioned rest closure: prevents premature closure on interior punctuation such as
 * `self.` in Python, `a->b.` in C, or `3.14` in decimals, purely from calibrated wave reflection
 * and open delimiter/frame state (zero ASCII or language hardcodes). */
bool pin_stack_context_rest(const Athena *a, const PinStack *ps, size_t sym,
                            const size_t *next_drive, size_t np) {
    const struct PinBody *b = ps ? ps->body : NULL;
    bool tr = a && b && b->just_closed_chiral && a->h.res.built && a->h.res.trail_rest_sym != NONE && sym == a->h.res.trail_rest_sym;
    if (!a || (!athena_is_learned_rest(a, sym) && !tr)) return false;
    if (ps && ps->delim_open) return false;
    bool primary_rest = tr || (a->line && sym == a->line) || (b && b->just_closed_step) || (b && b->just_closed_chiral);
    if (primary_rest) return true;
    if (!next_drive || !np || !a->h.n) return true;

    const Simplex *m0 = &a->h.lv[0].m;
    size_t lim = np < m0->n_ports ? np : m0->n_ports;
    size_t sep_mass = 0, cont_mass = 0, max_d = 0, best_p = 0;
    for (size_t p = 0; p < lim; p++) {
        size_t d = next_drive[p];
        if (!d) continue;
        if (d > max_d) max_d = d, best_p = p;
        size_t sp = m0->port_sym[p];
        if (pin_sym_is_sep_or_idle(a, sp)) sep_mass += d;
        else cont_mass += d;
    }
    if (!sep_mass && !cont_mass) return true;
    /* Interior member-access / decimal / namespace rest: calibrated continuation overwhelmingly
     * prefers an immediate non-separator symbol over a separator/space/newline/end-of-clause! */
    if (cont_mass > sep_mass) return false;
    size_t tot = sep_mass + cont_mass;
    size_t bsym = best_p < lim ? m0->port_sym[best_p] : NONE;
    if (max_d >= (tot >> 1) && !pin_sym_is_sep_or_idle(a, bsym)) return false;
    return true;
}

bool pin_stack_should_close(const PinStack *ps, const Athena *a, size_t last_sym,
                            const size_t *next_drive, size_t np) {
    if (!ps || !a || !ps->reply_syms) return false;
    const struct PinBody *b = ps->body;
    if (ps->open_pins || (b && b->sensory_open)) return false;
    if (!pin_stack_context_rest(a, ps, last_sym, next_drive, np)) return false;
    if (b && (b->just_closed_chiral || b->just_closed_step)) return true;
    if (b && b->just_closed_delim && b->prompt_delim_open && ps->closed_pins) return true;
    if (ps->content_units) return true;
    return false;
}

static bool pin_score_ep_units(const Athena *a, PinStack *ps, size_t *prev_ep, size_t *prev_closed,
                               size_t *prev_open, size_t W, size_t one, size_t lg_one,
                               size_t max_lock_p, bool *closed_unit, size_t *basin_kl_q16,
                               size_t *antilock_q16, size_t *units_closed) {
    const FiberedResonance *r = &a->h.res;
    bool hit_cycle = false;
    while (*prev_ep < r->ep_len) {
        size_t u = r->ep_units[*prev_ep];
        if (u != r->idle_unit && !pin_unit_is_sep(&a->h, u) && !pin_unit_is_rest(a, u)) {
            *closed_unit = true;
            (*units_closed)++;
            /* 1. L18 GenerativeFlock mutual-loss basin divergence (prompt-anchored, zero reward). */
            size_t msup = resonance_macro_prompt_support(r, u, W);
            if (msup < one) {
                size_t lg_ms = hold_lg(msup ? msup : 1);
                if (lg_one > lg_ms) *basin_kl_q16 += lg_one - lg_ms;
            }
            /* 2. L05 FaceCurrents anti-lock dissipation: strictly zero-progress 1/2/phrase cycles. */
            if (ps->body && ps->closed_pins == *prev_closed && ps->open_pins >= *prev_open) {
                size_t lp = pin_detect_short_lock(ps->body, u, ps->body->reply_hist_n);
                if (lp) {
                    hit_cycle = true;
                    size_t cap_p = ps->body->hist_cap ? ps->body->hist_cap : pin_hist_default();
                    size_t inv = lp <= max_lock_p ? (max_lock_p + 1 - lp) : 1;
                    size_t boost = lp <= max_lock_p ? (one << (1 + 1)) : one;
                    *antilock_q16 += boost + ((one << 1) * inv) / max_lock_p +
                                     (one * (cap_p - (lp < cap_p ? lp : cap_p - 1))) / cap_p;
                }
            }
            *prev_closed = ps->closed_pins;
            *prev_open = ps->open_pins;
        }
        (*prev_ep)++;
    }
    return hit_cycle;
}

static bool pin_top2_ports(const size_t *drv, size_t np, size_t floor_d, size_t *bp1, size_t *bd1,
                           size_t *bp2, size_t *bd2) {
    *bp1 = *bp2 = 0, *bd1 = *bd2 = 0;
    for (size_t p = 0; p < np; p++) {
        size_t d = drv[p];
        if (!d) continue;
        if (d > *bd1) { *bp2 = *bp1, *bd2 = *bd1, *bp1 = p, *bd1 = d; }
        else if (d > *bd2) { *bp2 = p, *bd2 = d; }
    }
    return *bd2 >= floor_d && *bp2 != *bp1;
}

static bool pin_at_word_bound(const Athena *a) {
    const Level *L0 = &a->h.lv[0];
    size_t at = L0->places[a->h.here].at;
    return !at || (a->h.res.idle_unit != NONE && L0->runs.node[at].n == a->h.res.idle_unit) ||
           (!L0->runs.node[at].parent && pin_sym_is_sep_or_idle(a, L0->runs.node[at].sym));
}

static bool pin_port_is_return(const Athena *a, const PinStack *ps, size_t port) {
    if (!a || !ps || !ps->body || !a->h.n) return false;
    const Level *L0 = &a->h.lv[0];
    if (port >= L0->m.n_ports) return false;
    size_t sym = L0->m.port_sym[port];
    const struct PinBody *b = ps->body;
    size_t idle_sym = (a->h.res.built && a->h.res.idle_unit != NONE) ? pin_unit_first_sym(&a->h, a->h.res.idle_unit) : NONE;
    if (sym == idle_sym && sym == b->prev_sym && b->idle_streak >= 1) return true;
    if (sym == b->prev_sym && b->idle_streak >= (1 << 1)) return true;
    if (pin_sym_is_sep_or_idle(a, sym)) return false;
    size_t at = L0->places[a->h.here].at;
    size_t nxt = runs_find(&L0->runs, at, sym);
    if (nxt == NONE) return false;
    size_t u = L0->runs.node[nxt].n;
    if (u == NONE || u == a->h.res.idle_unit || pin_unit_is_sep(&a->h, u)) return false;
    size_t lim = b->reply_hist_n < b->hist_n ? b->reply_hist_n : b->hist_n;
    if (lim > b->hist_cap) lim = b->hist_cap;
    for (size_t k = 0; k < lim; k++)
        if (pin_hist_back(b, k) == u) return true;
    return false;
}

static size_t pin_cayley_jr_pick(const Athena *a, PinStack *ps, const size_t *drv, size_t np,
                                 bool ablate_j, bool *redirected_out) {
    if (redirected_out) *redirected_out = false;
    if (!drv || !np) return 0;
    size_t best_p = 0, best_d = 0, best_fwd_p = NONE, best_fwd_d = 0, best_rest_p = NONE, best_rest_d = 0;
    for (size_t p = 0; p < np; p++) {
        size_t d = drv[p];
        if (!d) continue;
        if (d > best_d) best_d = d, best_p = p;
        size_t sym = a->h.lv[0].m.port_sym[p];
        if (athena_is_learned_rest(a, sym)) { if (d > best_rest_d) best_rest_d = d, best_rest_p = p; }
        else if (!pin_port_is_return(a, ps, p) && !pin_sym_is_sep_or_idle(a, sym)) { if (d > best_fwd_d) best_fwd_d = d, best_fwd_p = p; }
    }
    if (!best_d) return 0;
    bool is_ret = pin_port_is_return(a, ps, best_p);
    bool at_wb = pin_at_word_bound(a);
    bool best_sep = pin_sym_is_sep_or_idle(a, a->h.lv[0].m.port_sym[best_p]);
    bool smith_out = at_wb && !best_sep && ps && ps->body && ps->body->smith.spiral_out_streak >= (1 << 1);
    if (!ablate_j && (is_ret || smith_out) && best_fwd_p != NONE && best_fwd_p != best_p) {
        if (ps && ps->body) ps->body->lift.skew_redirects++;
        if (redirected_out) *redirected_out = true;
        return best_fwd_p;
    }
    if (!ablate_j && ps && !ps->open_pins && ps->content_units && best_rest_p != NONE &&
        a->h.res.gamma_turn_q16 && best_rest_d >= (best_d >> (1 << 1)))
        return best_rest_p;
    return best_p;
}

typedef struct { size_t lift_returns, x_end_mag, halt_plus_nll; } PinScore;
static bool pin_score_better(PinScore a, PinScore b) {
    if (a.lift_returns != b.lift_returns) return a.lift_returns < b.lift_returns;
    if (a.x_end_mag != b.x_end_mag) return a.x_end_mag < b.x_end_mag;
    return a.halt_plus_nll < b.halt_plus_nll;
}
static PinScore pin_eval_score(const PinStack *ps, size_t lift_ret0, size_t nll_q16, size_t steps) {
    size_t lr = (ps && ps->body && ps->body->lift.lift_returns > lift_ret0) ? (ps->body->lift.lift_returns - lift_ret0) : 0;
    size_t x_end = (ps && ps->body) ? ps->body->smith.x_t_mag_q16 : (ps ? (ps->open_pins << HOLD_FRACTION) : 0);
    size_t hd = (ps && ps->body) ? ps->body->smith.halt_dist_q16 : 0;
    return (PinScore){lr, x_end, hd + (nll_q16 / (steps ? steps : 1))};
}

typedef struct { size_t st, sym, steps, nll, bkl, al, ep, pc, po, uc; bool cu, saw; void *snap; } PinRoll;
static void pin_roll_run(Athena *a, PinStack *ps, const PinRolloutOps *ops, PinRoll *rl, PinRoll *alt,
                         size_t horizon, size_t floor_d, size_t W, size_t one, size_t lgW, size_t lg_one,
                         size_t max_lock_p, bool ablate_j, size_t **tmp_drv, size_t *np_cap) {
    for (size_t st = rl->st; st < horizon; st++) {
        size_t cur_np = a->h.lv[0].m.n_ports;
        if (cur_np > *np_cap) *np_cap = cur_np, *tmp_drv = resized(*tmp_drv, *np_cap, sizeof **tmp_drv);
        size_t got = ops->probe_drive(a, ps, *tmp_drv, *np_cap);
        bool valid_d = (got == cur_np && cur_np > 0);
        if (pin_stack_should_close(ps, a, rl->sym, valid_d ? *tmp_drv : NULL, cur_np) || !valid_d) break;
        if (rl->uc >= (1 + 1) && ops->wave_suscept_q16 && ops->wave_suscept_q16(*tmp_drv, cur_np, W) < (one >> 1)) break;
        if (alt && !rl->saw && pin_at_word_bound(a)) {
            size_t bp1 = 0, bd1 = 0, bp2 = 0, bd2 = 0;
            if (!pin_top2_ports(*tmp_drv, cur_np, floor_d, &bp1, &bd1, &bp2, &bd2)) { if (!bd1) break; }
            else {
                if (alt->snap) ops->snap_free(alt->snap);
                *alt = *rl, alt->snap = ops->snap_take(a, ps), alt->st = st + 1, alt->steps = st + 1;
                alt->sym = a->h.lv[0].m.port_sym[bp2], alt->nll = rl->nll + (lgW > hold_lg(bd2) ? lgW - hold_lg(bd2) : 0);
            }
        }
        size_t pk = pin_cayley_jr_pick(a, ps, *tmp_drv, cur_np, ablate_j, NULL), pd = (*tmp_drv)[pk];
        if (!pd) break;
        rl->nll += lgW > hold_lg(pd) ? lgW - hold_lg(pd) : 0, rl->sym = a->h.lv[0].m.port_sym[pk], ops->step_sym(a, ps, rl->sym), rl->steps++;
        if (pin_score_ep_units(a, ps, &rl->ep, &rl->pc, &rl->po, W, one, lg_one, max_lock_p, &rl->cu, &rl->bkl, &rl->al, &rl->uc)) rl->saw = true;
    }
}

/* BoundaryDuality-faithful multi-fiber circulation selector with live Smith Chart & Cayley (J, R). */
size_t pin_circulate_select(Athena *a, PinStack *ps, const PinRolloutOps *ops,
                            const size_t *base_drive, size_t np, size_t k_fibers,
                            size_t max_rem, bool *forked_out) {
    if (forked_out) *forked_out = false;
    if (!a || !base_drive || !np || !a->h.n) return NONE;
    const Simplex *m0 = &a->h.lv[0].m;
    size_t lim_np = np < m0->n_ports ? np : m0->n_ports, best_p = 0, best_d = 0;
    for (size_t p = 0; p < lim_np; p++) if (base_drive[p] > best_d) best_d = base_drive[p], best_p = p;
    if (!best_d) return NONE;
    bool ablate_j = a->h.res.ablate_smith_j;
    size_t W = m0->wave ? m0->wave : ((size_t)1 << (SPAN_PLACES >> 1)), one = pin_one(), lgW = hold_lg(W), lg_one = hold_lg(one);
    bool best_ret = ps ? pin_port_is_return(a, ps, best_p) : false;
    bool smith_risk = ps && ps->body && (ps->body->smith.cur.tpow_q16 < (one >> 1) || ps->body->smith.spiral_out_streak >= (1 << 1));
    bool can_roll = ps && ops && ops->snap_take && ops->snap_restore && ops->snap_free && ops->probe_drive && ops->step_sym && k_fibers > 1 && max_rem > 0;
    if (!can_roll) return m0->port_sym[(!ablate_j && (best_ret || smith_risk)) ? pin_cayley_jr_pick(a, ps, base_drive, lim_np, ablate_j, NULL) : best_p];
    size_t suscept = ops->wave_suscept_q16 ? ops->wave_suscept_q16(base_drive, lim_np, W) : 0;
    bool at_bound = pin_at_word_bound(a), echo_armed = (ps->body && ps->body->idle_streak >= CHAR_BIT) || (ps->body && pin_recent_repeat(ps->body));
    if (!best_ret && !smith_risk && (!at_bound || (!echo_armed && ops->wave_suscept_q16 && suscept < (one >> (1 + 1))) ||
        (!echo_armed && best_d > W - (W >> (HOLD_FRACTION >> (1 + 1)))))) return m0->port_sym[best_p];
    size_t *tp = nought(k_fibers, sizeof *tp), *td = nought(k_fibers, sizeof *td), n_top = 0;
    enum : size_t { FORK_FLOOR_SHIFT = 3 }; size_t floor_d = W / ((k_fibers << FORK_FLOOR_SHIFT) + 1);
    if (!floor_d) floor_d = 1;
    for (size_t p = 0; p < lim_np; p++) {
        size_t d = base_drive[p];
        if (d < floor_d) continue;
        size_t ins = n_top;
        while (ins > 0 && d > td[ins - 1]) ins--;
        if (ins < k_fibers) {
            size_t sh = n_top < k_fibers ? n_top : k_fibers - 1;
            for (size_t s = sh; s > ins; s--) tp[s] = tp[s - 1], td[s] = td[s - 1];
            tp[ins] = p, td[ins] = d;
            if (n_top < k_fibers) n_top++;
        }
    }
    if (!ablate_j && (best_ret || smith_risk) && n_top == 1) {
        size_t sym = m0->port_sym[pin_cayley_jr_pick(a, ps, base_drive, lim_np, false, forked_out)];
        return free(tp), free(td), sym;
    }
    if (n_top <= 1) { size_t sym = m0->port_sym[n_top ? tp[0] : best_p]; return free(tp), free(td), sym; }
    if (forked_out) *forked_out = true;
    void *snap = ops->snap_take(a, ps);
    size_t dyn_h = hold_places(a->h.units + 1);
    if (dyn_h < CHAR_BIT) dyn_h = CHAR_BIT;
    size_t horizon = max_rem < dyn_h ? max_rem : dyn_h, np_cap = lim_np + 1, *tmp_drv = nought(np_cap, sizeof *tmp_drv);
    size_t best_cand = tp[0], max_lock_p = pin_cycle_span(), lift_ret0 = ps->body ? ps->body->lift.lift_returns : 0;
    PinScore best_sc = {SIZE_MAX, SIZE_MAX, SIZE_MAX};
    for (size_t c = 0; c < n_top; c++) {
        ops->snap_restore(a, ps, snap);
        if (ps->body && ps->body->smith.have_prev)
            resonance_set_smith(&a->h.res, ps->body->smith.cur.tpow_q16, ps->body->smith.spiral_out_streak, ps->open_pins);
        size_t d0 = td[c] ? td[c] : 1;
        PinRoll rl = {.st = 1, .sym = m0->port_sym[tp[c]], .steps = 1, .nll = lgW > hold_lg(d0) ? lgW - hold_lg(d0) : 0,
                      .ep = a->h.res.ep_len, .pc = ps->closed_pins, .po = ps->open_pins}, alt = {.sym = NONE};
        ops->step_sym(a, ps, rl.sym);
        if (pin_score_ep_units(a, ps, &rl.ep, &rl.pc, &rl.po, W, one, lg_one, max_lock_p, &rl.cu, &rl.bkl, &rl.al, &rl.uc)) rl.saw = true;
        pin_roll_run(a, ps, ops, &rl, &alt, horizon, floor_d, W, one, lgW, lg_one, max_lock_p, ablate_j, &tmp_drv, &np_cap);
        PinScore sc = pin_eval_score(ps, lift_ret0, rl.nll + rl.bkl + rl.al, rl.steps);
        if (rl.saw && alt.snap && alt.sym != NONE) {
            ops->snap_restore(a, ps, alt.snap);
            if (ps->body && ps->body->smith.have_prev)
                resonance_set_smith(&a->h.res, ps->body->smith.cur.tpow_q16, ps->body->smith.spiral_out_streak, ps->open_pins);
            ops->step_sym(a, ps, alt.sym);
            (void)pin_score_ep_units(a, ps, &alt.ep, &alt.pc, &alt.po, W, one, lg_one, max_lock_p, &alt.cu, &alt.bkl, &alt.al, &alt.uc);
            pin_roll_run(a, ps, ops, &alt, NULL, horizon, floor_d, W, one, lgW, lg_one, max_lock_p, ablate_j, &tmp_drv, &np_cap);
            PinScore alt_sc = pin_eval_score(ps, lift_ret0, alt.nll + alt.bkl + alt.al, alt.steps);
            if (pin_score_better(alt_sc, sc)) sc = alt_sc;
        }
        if (alt.snap) ops->snap_free(alt.snap);
        if (pin_score_better(sc, best_sc)) best_sc = sc, best_cand = tp[c];
    }
    ops->snap_restore(a, ps, snap), ops->snap_free(snap), free(tmp_drv), free(tp), free(td);
    if (ps->body && ps->body->smith.have_prev)
        resonance_set_smith(&a->h.res, ps->body->smith.cur.tpow_q16, ps->body->smith.spiral_out_streak, ps->open_pins);
    return m0->port_sym[best_cand];
}
