/* athena.c: Athena as one object (athena.h). Her wiring, moved here from `holarchy panel` as it stood on December 17 (main
 * fd678b3d5), every row it answered the same. */
#define _DEFAULT_SOURCE /* posix_fadvise and madvise: what she has read and written let go from the cache */
#include "athena/athena.h"

#include <fcntl.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

enum {
    OCTETS = UCHAR_MAX + 1,
    LV_TWO = 1 << 1,
    WORD_BUF_MAX = (size_t)1 << (1 + (1 << (1 << 1))), /* 32 */
    IO_BUF_SHIFT = (CHAR_BIT << 1) + ((1 << 1) | 1) + (1 << 1) + 1, /* 22 -> 4 MiB */
    VERIFIED_RING_SHIFT = (CHAR_BIT << 1) + (1 << (1 << 1)) /* 20 -> 1 MiB */
}; /* the kinds an octet can be: the counters', the steps' and the binder's */

static size_t now_ms(const Athena *a) { return a->clock ? a->clock() : 0; }

/* A symbol a kept try of the steps rests on, or the verified record delimiter a->line
 * (never a letter — discover_line_sym enforces terminator + bilateral word-boundary laws;
 * when a->line == 0, Registers falls through to exposure_rest() + cut_of()). */
static bool rests_steps(const void *of, size_t sym) { /* the rests of her kept codes, the placed readings whose numerals are found: on
                                                     * the web the steps kept readings of markup resting at letters, the binder cut at
                                                     * a, i, l, n, p and t, and at 1 GiB her binding rows fell to none */
    const Athena *a = of;
    const Steps *s = &a->st;
    if (a->line && sym == a->line) return true;
    for (size_t k = 0; k < s->n_kept; k++) {
        const Try *t = &s->tries[s->kept[k]];
        if (!t->dead && t->rest == sym && t->read == READ_PLACED && t->base) return true;
    }
    return false;
}

static size_t brackets_counted(const void *of, size_t sym) { /* the counters' letters: 1 opens, 2 closes, as they were once they had
                                                              * heard as much as the binder asking has */
    const Bracketing *b = of;
    return counters_letter_as(b->cs, sym, b->reg->heard);
}

static size_t brackets_forbid(const void *of, size_t sym) {
    const Athena *a = of; size_t rs = shape_primary_rec_sep(&a->shape);
    if ((a->line && sym == a->line) || (rs != NONE && sym == rs)) return (size_t)1 << HOLD_FRACTION;
    return counters_guard(&a->cs, sym);
}
static size_t brackets_role(const void *of, size_t sym) {
    const Counters *c = of;
    if (!c || !c->n_letters || sym >= c->kinds) return 0;
    if (c->opens[sym]) return ((c->opens[sym] - 1) << 1) | 1;
    if (c->shuts[sym]) return c->shuts[sym] << 1;
    return 0;
}

/* Stage 21.B / Epoch 2: Learned boundary callbacks for Membrane unified with athena_is_learned_rest.
 * Once a->reg.settled or a->line is set, zero ASCII assumptions apply (unsettled cuts are ignored). */
static bool athena_mem_rest(const void *ctx, size_t sym) {
    const Athena *a = ctx;
    if (a->mem_snap_live) return sym < OCTETS ? a->mem_rest_snap[sym] : false;
    if (a->reg.settled) return athena_is_learned_rest(a, sym);
    if (a->line) return sym == a->line;
    size_t bc_rest = shape_primary_rec_sep(&a->shape);
    return bc_rest != NONE && sym == bc_rest;
}

static bool athena_mem_sep(const void *ctx, size_t sym) {
    const Athena *a = ctx;
    if (a->mem_snap_live) return sym < OCTETS ? a->mem_sep_snap[sym] : false;
    if (athena_mem_rest(ctx, sym) || (a->made.sight && sym - a->made.first < a->made.kinds)) return true;
    enum : size_t { MEM_SEP_MIN_SEEN = 16 }; if (a->reg.settled && !a->reg.cut_short && a->reg.space != NONE && a->reg.seen > MEM_SEP_MIN_SEEN) {
        if (a->h.n_cut0 && sym < a->h.n_cut0 && a->h.cut0[sym] != CUT_FREE) return a->h.cut0[sym] == CUT_SEP;
        if (a->reg.sep && sym < a->reg.kinds) return a->reg.sep[sym];
    }
    if (a->line) return sym == a->line;
    size_t bc_sep = shape_primary_tok_sep(&a->shape);
    return bc_sep != NONE && sym == bc_sep;
}

static bool shape_cue_cb(const void *of, size_t sym) {
    return shape_byte_is_cue((const ShapeEngine *)of, sym);
}

static size_t res_bridge_count(const void *ctx) {
    const Holarchy *h = ctx;
    if (!h) return 0;
    size_t cnt = 0;
    for (size_t i = 0; i < h->res.frame.n_slots; i++)
        if (h->res.frame.slots[i].alive) cnt++;
    return cnt;
}
static bool res_bridge_get(const void *ctx, size_t idx, size_t *unit_out, size_t *cid_out, size_t *depth_out) {
    const Holarchy *h = ctx;
    if (!h) return false;
    size_t seen = 0;
    for (size_t i = 0; i < h->res.frame.n_slots; i++) {
        const RelSlot *sl = &h->res.frame.slots[i];
        if (!sl->alive) continue;
        if (seen++ == idx) {
            if (unit_out) *unit_out = sl->unit;
            if (cid_out) *cid_out = sl->tax_facet;
            if (depth_out) *depth_out = sl->scope_depth;
            return true;
        }
    }
    return false;
}
static void res_bridge_bind(void *ctx, size_t unit, size_t cid, size_t depth) {
    Holarchy *h = ctx;
    if (!h) return;
    rel_frame_bind_temp(&h->res.frame, unit, cid, depth, holarchy_scope_current_id(h), true, !h->rollout_probe);
}

void athena_mem_snap_begin(Athena *a) {
    a->mem_snap_live = false;
    for (size_t s = 0; s < OCTETS; s++) a->mem_rest_snap[s] = athena_mem_rest(a, s), a->mem_sep_snap[s] = athena_mem_sep(a, s);
    a->mem_snap_live = true;
}
void athena_mem_snap_end(Athena *a) { a->mem_snap_live = false; }

/* Stage 21.B: Cross-modal sensory prototype co-occurrence feed from Membrane into CosetAtlas. */
static size_t athena_unit_modal(const void *ctx, size_t unit, size_t *proto_out, size_t *cnt_out,
                                size_t cap, size_t *ep_cnt_out, size_t *grade_mask_out) {
    const Athena *a = ctx;
    if (ep_cnt_out) *ep_cnt_out = 0;
    if (grade_mask_out) *grade_mask_out = 0;
    if (!a || !a->made.sight || !a->membrane.chart.levels || !a->h.n) return 0;
    size_t len = holarchy_spell(&a->h, 0, unit, NULL, 0);
    if (!len) return 0;
    size_t sbuf[WORD_BUF_MAX], *syms = len <= WORD_BUF_MAX ? sbuf : nought(len, sizeof *syms);
    unsigned char bbuf[WORD_BUF_MAX], *bytes = len <= WORD_BUF_MAX ? bbuf : nought(len, 1);
    holarchy_spell(&a->h, 0, unit, syms, len);
    size_t out = 0;
    bool ok = true;
    for (size_t i = 0; i < len && ok; i++) ok = syms[i] < OCTETS, bytes[i] = (unsigned char)(ok ? syms[i] : 0);
    if (ok) out = membrane_word_modal(&a->membrane, bytes, len, proto_out, cnt_out, cap, ep_cnt_out, grade_mask_out);
    if (syms != sbuf) free(syms), free(bytes);
    return out;
}
static size_t athena_unit_spell(const void *ctx, size_t unit, size_t *out, size_t cap) {
    return holarchy_spell(&((const Athena *)ctx)->h, 0, unit, out, cap);
}

/* Stage 21.B: Symmetric Sensory -> Symbolic generation bridge on the Rings knower.
 * When live sensory turns are present in the prompt (membrane.q_len > 0) and Athena is
 * speaking text (h.saying), project top grounded words through the prefix-telescoping Saying
 * trie with bounded Flock odds, preserving exact knower count and backward compatibility. */
static void athena_sees_hear(void *self, size_t sym) { Athena *a = self; a->sees.hear(a->sees.self, sym); }
static void athena_sees_follow(void *self, size_t sym) { Athena *a = self; a->sees.follow(a->sees.self, sym); }
static void athena_sees_heed(void *self, size_t sym) { Athena *a = self; (a->sees.heed ? a->sees.heed : a->sees.follow)(a->sees.self, sym); }
static void athena_sees_rest(void *self) { Athena *a = self; a->mem_q_len = 0, saying_clear(&a->mem_said, (size_t)1 << HOLD_FRACTION), a->sees.rest(a->sees.self); }
static bool athena_sees_holds(void *self) { Athena *a = self; return a->sees.holds ? a->sees.holds(a->sees.self) : false; }
static void mem_inert_h(void *self, size_t sym) { (void)self, (void)sym; }
static void mem_inert_r(void *self) { (void)self; }
static bool athena_sees_says(void *self, size_t *tilt, size_t n_sym, size_t *state) { Athena *a = self; return a->sees.says(a->sees.self, tilt, n_sym, state); }
static bool athena_mem_says(void *self, size_t *tilt, size_t n_sym, size_t *state) {
    Athena *a = self;
    if (!a->membrane.chart.levels || !a->membrane.q_len || !a->membrane.n_words ||
        (a->h.turn_read && *a->h.turn_read) || !a->h.n || !a->h.lv[0].runs.n_nodes) return false;
    size_t one = (size_t)1 << HOLD_FRACTION, top_k = a->membrane.n_words;
    size_t *ids = nought(top_k, sizeof *ids), *wt = nought(top_k, sizeof *wt);
    Ratio *scs = nought(top_k, sizeof *scs);
    size_t got = membrane_query_words(&a->membrane, ids, scs, top_k);
    for (size_t i = 0; i < got; i++) wt[i] = membrane_vocation_tilt(&a->membrane, scs[i], ids[i]);
    const Runs *R = &a->h.lv[0].runs;
    size_t cur_at = a->h.lv[0].places[a->h.here].at, clen = 0, ccap = 0, *cur = NULL;
    for (size_t z = cur_at; z; z = R->node[z].parent) cur = room_for(cur, &ccap, clen + 1, sizeof *cur), cur[clen++] = R->node[z].sym;
    for (size_t i = 0; i < (clen >> 1); i++) { size_t tmp = cur[i]; cur[i] = cur[clen - 1 - i], cur[clen - 1 - i] = tmp; }
    bool all_whole = got > 0 && a->membrane.q_tok_len == clen;
    for (size_t j = 0; all_whole && j < clen; j++) all_whole = cur[j] == (size_t)a->membrane.q_tok[j];
    saying_clear(&a->mem_said, one);
    for (size_t i = 0; all_whole && i < got; i++) {
        size_t len = 0, at = 0; const unsigned char *bytes = membrane_spell(&a->membrane, ids[i], &len);
        if (!bytes || !len) { all_whole = false; break; }
        for (size_t j = 0; j < len && at != NONE; j++) at = runs_find(R, at, (size_t)bytes[j]);
        if (at == NONE || R->node[at].n == NONE) { all_whole = false; break; }
        saying_lay(&a->mem_said, &a->h, R->node[at].n, NONE, wt[i]);
    }
    a->mem_q_len = a->membrane.q_len;
    bool mem_ok = false;
    for (size_t x = 0; x < n_sym; x++) tilt[x] = one;
    if (all_whole && a->mem_said.all[SAY_COUNT]) {
        mem_ok = saying_says(&a->mem_said, &a->h, cur_at, tilt, n_sym);
        for (size_t x = 0; x < n_sym; x++) if (x - a->made.first < a->made.kinds) tilt[x] = one;
    } else if (got) {
        /* Exact fiberLift fallback when any grounded word lacks a whole L0->runs unit or cut differs. */
        size_t plen = a->membrane.q_tok_len ? a->membrane.q_tok_len : clen;
        unsigned __int128 *num = nought(n_sym + 1, sizeof *num), *den = nought(n_sym + 1, sizeof *den);
        for (size_t i = 0; i < got; i++) {
            size_t len = 0; const unsigned char *bytes = membrane_spell(&a->membrane, ids[i], &len);
            if (!bytes || len < plen) continue;
            bool match = true;
            for (size_t j = 0; j < plen && match; j++) match = (size_t)bytes[j] == (a->membrane.q_tok_len ? (size_t)a->membrane.q_tok[j] : cur[j]);
            if (!match) continue;
            size_t slot = ids[i] < a->membrane.word_slot_cap ? a->membrane.word_slot[ids[i]] : NONE;
            size_t pw = (slot != NONE && a->membrane.words[slot].ep_cnt) ? a->membrane.words[slot].ep_cnt : 1;
            if (len == plen) {
                for (size_t x = 0; x < n_sym; x++) if (x - a->made.first >= a->made.kinds && athena_mem_rest(a, x)) num[x] += (unsigned __int128)pw * wt[i], den[x] += pw;
                continue;
            }
            size_t nxt = (size_t)bytes[plen];
            if (nxt < n_sym && nxt - a->made.first >= a->made.kinds) num[nxt] += (unsigned __int128)pw * wt[i], den[nxt] += pw;
        }
        for (size_t x = 0; x < n_sym; x++) if (den[x]) { size_t v = (size_t)(num[x] / den[x]); tilt[x] = v ? v : 1, mem_ok = true; }
        free(num), free(den);
    }
    free(cur), free(wt), free(ids), free(scs);
    if (mem_ok) *state = 0;
    return mem_ok;
}

static void athena_on_unit(void *ctx, size_t unit, bool learn) {
    Athena *a = ctx;
    if (!a || a->h.n <= 1) return;
    Knower up = unit_age_above(&a->unit_age);
    if (learn) up.hear(up.self, unit);
    else up.follow(up.self, unit);
}

void athena_init(Athena *a, Crew *crew, Card *card, Made made) {
    *a = (Athena){.made = made, .crew = crew, .card = card, .loaded_format = ATHENA_FORMAT};
    Holarchy *h = &a->h;
    holarchy_init(h, made.levels), holarchy_surfaces(h, crew, card);
    counters_init(&a->cs, OCTETS), steps_init(&a->st, OCTETS), a->st.crew = crew; /* a stretch's tries learn on every core */
    a->eye = made.sight && made.places > 1 && card && card_processors(card) > 1 ? card_stream(card) : NULL; /* the rings' own stream: they
                                                                                    * hear in order beside the places on the same context */
    simplex_init(&a->mouth, NULL), rings_init(&a->rings, made.kinds, &a->mouth, a->eye ? a->eye : card), a->rings.first = made.first; /* with a
                                                                                    * card, every figure scores a turn there at once */
    a->rings.crew = crew;
    if (made.sight) a->rings.zoned = a->rings.by_name = a->rings.centred = true; /* one set of centred figures, several a name */
    a->rings.fine = true; /* the figures hold the band below the coarse one too */
    h->masked = true;     /* a run of the places not ended by a separator ends where the certainty halved a symbol before */
    holarchy_registers_init(&a->reg, h), a->reg.others = made.first, a->reg.n_others = made.sight ? made.kinds : 0; /* a raster is
                                                                                                                     * the rings' */
    a->bk = (Bracketing){&a->cs, &a->reg};
    a->reg.rests = rests_steps, a->reg.rests_of = a, a->reg.bracket = brackets_counted, a->reg.bracket_of = &a->bk, a->reg.kinds = OCTETS;
    a->unit_age = (UnitAge){.h = &a->h, .relative = true, .paired = true};
    shape_init(&a->shape, &a->h, OCTETS);
    a->shape.rings = &a->rings;
    a->shape.slots = (ResSlotBridge){&a->h, res_bridge_count, res_bridge_get, res_bridge_bind};
    a->h.on_unit = athena_on_unit, a->h.on_unit_ctx = a;
    saying_clear(&a->mem_said, (size_t)1 << HOLD_FRACTION);
}

void athena_know_one(Athena *a, const char *name, Knower k) {
    a->knower_name = room_for(a->knower_name, &a->names_cap, a->h.n_knowers + 1, sizeof *a->knower_name);
    a->knower_name[a->h.n_knowers] = name, holarchy_know(&a->h, k);
}

static void known(Athena *a, const char *name, Knower k) { athena_know_one(a, name, k); }

/* The laboratory supplies its own slots. A persisted instance has
 * one wiring and a corresponding complete state walk. */
static void instance(Athena *a) {
    a->st.calibrated = true;
    a->st.unblind = true;
    a->h.lv[0].m.resolved = true;
    for (size_t k = 0; k < a->h.n; k++) a->h.lv[k].m.unified = true;
    a->h.res.enabled = true;
    a->h.read_structure = true;
    a->h.forbids = brackets_forbid, a->h.forbids_of = a;
    a->h.delim_role = brackets_role, a->h.delim_role_of = &a->cs;
    a->h.shape_cue = shape_cue_cb, a->h.shape_cue_of = &a->shape;
    if (a->made.sight) {
        Rings *r = &a->rings;
        a->cs.first = r->first, a->cs.banded = r->kinds;
        a->hearing = &a->comparisons;
        r->peer = hearing_init(a->hearing,r->kinds,a->eye ? a->eye : a->card);
        r->membrane = &a->membrane;
        a->membrane.is_sep = athena_mem_sep;
        a->membrane.is_rest = athena_mem_rest;
        a->membrane.bound_ctx = a;
        a->hearing->turns = r;
        a->hearing->rule = VOTE_COVERAGE;
        r->timed = r->relative = a->entrances.relative = true;
        r->entry = &a->entrances, r->boundary = &a->h.lv[0].m;
        a->h.turn_read = &r->reading;
    }
    if (a->made.bound) {
        Registers *r = &a->reg;
        r->two_sided = true;
        r->class_of = holarchy_unit_coset, r->class_of_of = &a->h;
    }
}

void athena_know(Athena *a, AthenaSlot *slot, void *ctx) {
    Holarchy *h = &a->h;
    if (!slot) instance(a);
    a->opens = counters_knower(&a->cs), a->adds = steps_knower(&a->st);
    a->opens.enter = NULL; /* the counters have one place, hers (above) */
    a->opens.hers = a->adds.hers = a->hers;
    if (slot) slot(ctx, a, SLOT_FIRST);
    if (!a->made.bare) known(a, "opens", a->opens), known(a, "steps", a->adds);
    if (slot) slot(ctx, a, SLOT_STEPS);
    if (a->made.bound) known(a, "registers", holarchy_registers(&a->reg));
    if (a->h.n > 1 && !a->made.bare) known(a, "unit_age", unit_age_knower(&a->unit_age));
    if (!a->made.bare) {
        Knower sk = shape_knower(&a->shape);
        sk.hers = a->hers;
        known(a, "shape", sk);
    }
    if (slot) slot(ctx, a, SLOT_BINDER);
    Knower sees = a->sees = rings_knower(&a->rings);
    if (a->made.sight) h->lv[0].m.banded = a->rings.kinds, h->lv[0].m.band_first = a->made.first; /* her mouth draws a pixel's kinds a
                                                                                                * band at a time */
    if (a->made.sight) {
        Knower wrapped = sees;
        wrapped.self = a;
        wrapped.hear = athena_sees_hear, wrapped.follow = athena_sees_follow;
        wrapped.rest = athena_sees_rest, wrapped.says = athena_sees_says;
        wrapped.holds = athena_sees_holds, wrapped.heed = athena_sees_heed;
        known(a, "rings", wrapped), known(a, "gate", rings_gate(&a->rings));
        Knower mk = {.self = a, .hear = mem_inert_h, .follow = mem_inert_h, .rest = mem_inert_r, .says = athena_mem_says};
        known(a, "membrane", mk);
    }
}

static void rings_in_order(void *ctx) { /* strictly CODEC_SENSORY spans + paired symbolic label line */
    HearSeen *s = ctx;
    size_t t0 = now_ms(s->a), turns0 = s->rings->turns;
    Membrane *mem = s->rings->membrane;
    if (s->spans) {
        PortCodecConfig ccfg = {.first = s->a->made.first, .kinds = s->a->made.kinds, .sight = s->a->made.sight};
        for (size_t k = 0; k < s->spans->n && !atomic_load_explicit(s->cancel, memory_order_relaxed); k++) {
            const CodecSpan *sp = &s->spans->span[k];
            if (sp->kind != CODEC_SENSORY) continue;
            size_t start = sp->start, end = sp->start + sp->len, last_sen = end;
            while (last_sen > start && !port_codec_is_sensory_byte((size_t)s->buf[last_sen - 1], &ccfg)) last_sen--;
            bool has_lbl = mem && last_sen < end && k + 1 < s->spans->n && s->spans->span[k + 1].kind == CODEC_SYMBOLIC;
            for (size_t i = start; i < end && !atomic_load_explicit(s->cancel, memory_order_relaxed); i++) {
                if (has_lbl && i == last_sen) s->rings->membrane = NULL;
                s->sees.hear(s->sees.self, s->buf[i]);
            }
            if (has_lbl) {
                s->rings->membrane = mem;
                const CodecSpan *nxt = &s->spans->span[k + 1];
                size_t j = nxt->start, jend = nxt->start + nxt->len;
                bool closed = false;
                for (; j < jend && !atomic_load_explicit(s->cancel, memory_order_relaxed); j++) {
                    size_t sym = (size_t)s->buf[j];
                    membrane_stream_sym(mem, sym, true);
                    if (athena_mem_rest(s->a, sym)) { closed = true; break; }
                }
                if (!closed) membrane_stream_sym(mem, (size_t)s->buf[end - 1], true);
            }
        }
    }
    s->rings->unsaid = false, rings_settle(s->rings);
    s->frames = s->rings->turns >= turns0 ? s->rings->turns - turns0 : 0;
    s->ms = now_ms(s->a) - t0;
}

static void inert_hears(void *self, size_t sym) { (void)self, (void)sym; }
static void inert_rests(void *self) { (void)self; }
static bool inert_says(void *self, size_t *tilt, size_t n_sym, size_t *state) { return (void)self, (void)tilt, (void)n_sym, (void)state, false; }

static void counters_heard(void *ctx) { /* strictly CODEC_SYMBOLIC spans heard by the counters in order */
    HearCounted *c = ctx;
    size_t syms = 0;
    if (c->spans) {
        for (size_t k = 0; k < c->spans->n && !atomic_load_explicit(c->cancel, memory_order_relaxed); k++) {
            const CodecSpan *sp = &c->spans->span[k];
            if (sp->kind != CODEC_SYMBOLIC) continue;
            for (size_t i = sp->start, end = sp->start + sp->len;
                 i < end && !atomic_load_explicit(c->cancel, memory_order_relaxed); i++)
                counters_hear(c->cs, c->buf[i]), syms++;
        }
    }
    c->syms = syms;
    atomic_store_explicit(&c->cs->beside, false, memory_order_release);
}

void athena_sync_organs(Athena *a) {
    a->organs.binder_cuts = a->reg.reads;
    a->organs.steps_seen = a->st.heard;
    a->organs.shape_seen = a->shape.heard;
    a->organs.l2_closed = a->h.n > LV_TWO ? a->h.lv[LV_TWO].cuts : 0;
    a->organs.l3_closed = a->h.n > (LV_TWO | 1) ? a->h.lv[LV_TWO | 1].cuts : 0;
}

void athena_hear_begin(Athena *a, HearSession *hs, const unsigned char *buf, size_t bulk,
                       size_t work_bytes, bool defer_eye, bool attach_membrane, bool defer_shape) {
    Holarchy *h = &a->h;
    Rings *rings = &a->rings;
    size_t places = a->made.places ? a->made.places : 1;
    bool sight = a->made.sight, bare = a->made.bare;
    a->organs.codec_bytes[CODEC_SYMBOLIC] += hs->cspans.symbolic_bytes;
    a->organs.codec_bytes[CODEC_SENSORY] += hs->cspans.sensory_bytes;
    a->organs.codec_bytes[CODEC_BINARY] += hs->cspans.binary_bytes;
    if (a->budget) {
        size_t share = a->budget / places >> 1 >> 1 >> 1;
        size_t deep_b = hold_places(a->budget);
        size_t cap_l = hold_product(deep_b, deep_b, "lend cap");
        h->lend_most = share < cap_l ? share : cap_l;
        size_t str_cap = (size_t)1 << (CHAR_BIT - (1 << 1));
        h->hold.window = h->lend_most << 1 << 1;
        h->stretch_most = h->hold.window < str_cap ? h->hold.window : str_cap;
        h->hold.whole = h->here;
    }
    size_t deep = hold_places(hold_sum(a->st.heard, work_bytes ? work_bytes : 1, "what she has heard"));
    size_t min_ep = hold_product(deep, deep, "a share");
    size_t used = min_ep ? work_bytes / min_ep : places;
    hs->used = used < places ? (used ? used : 1) : places;
    if (work_bytes && !bare && a->st.calibrated && a->st.heard && (hs->used > 1 || a->st.n_place > 1) && !a->load_from) {
        steps_separate(&a->st);
        holarchy_partition(h, places);
    }
    if (sight) { size_t bk = (a->organs.codec_bytes[CODEC_SENSORY] || hs->cspans.sensory_bytes) ? a->rings.kinds : 0; h->lv[0].m.banded = a->cs.banded = bk; }
    atomic_init(&hs->cancel, false);
    hs->counted = (HearCounted){&a->cs, buf, bare ? NULL : &hs->cspans, 0, &hs->cancel};
    a->cs.as_of = true, atomic_store(&a->cs.beside, true);
    hs->counting = aside_begin(a->crew, counters_heard, &hs->counted);
    hs->t0 = now_ms(a);
    rings->unsaid = true;
    if (a->eye && rings->entry && !rings->deferred) rings_defer(rings);
    hs->seen = (HearSeen){a, a->sees, rings, buf, sight ? &hs->cspans : NULL, 0, 0, &hs->cancel};
    hs->was = malloc((h->n_knowers + 1) * sizeof *hs->was);
    if (h->n_knowers) memcpy(hs->was, h->knower, h->n_knowers * sizeof *hs->was);
    for (size_t j = 0; j < h->n_knowers; j++)
        if ((a->eye && (h->knower[j].self == rings || h->knower[j].self == a)) ||
            (!bare && bulk && h->knower[j].self == &a->cs) ||
            (sight && (h->knower[j].self == rings || h->knower[j].self == a)))
            h->knower[j] = (Knower){NULL, inert_hears, inert_hears, inert_rests, inert_says,
                                    h->knower[j].beside, h->knower[j].hers,
                                    NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL};
    if (attach_membrane && a->card && a->membrane.chart.levels && !a->membrane.card)
        membrane_attach_card(&a->membrane, a->card);
    athena_mem_snap_begin(a);
    (void)defer_shape, hs->defer_eye = a->eye && defer_eye, hs->defer_shape = false;
    hs->seeing = NULL;
    if (!a->eye) rings_in_order(&hs->seen);
    else if (!hs->defer_eye) hs->seeing = aside_begin(a->crew, rings_in_order, &hs->seen);
    hs->t1 = now_ms(a);
}

void athena_hear_start_eye(Athena *a, HearSession *hs) {
    if (hs->defer_eye && !hs->seeing) hs->seeing = aside_begin(a->crew, rings_in_order, &hs->seen);
}

void athena_hear_grow(Athena *a) {
    Holarchy *h = &a->h;
    if (!a->dropped) holarchy_heard(h);
    if (!a->made.bare && !a->dropped && h->n < ((size_t)1 << (1 << 1)) && holarchy_maybe_grow(h, a->budget)) {
        a->made.levels = h->n;
        for (size_t k = 0; k < h->n; k++) {
            h->lv[k].m.unified = a->st.calibrated;
            h->lv[k].m.deep_most = (!k && h->n > 1 && a->deep_most > (CHAR_BIT << 1)) ? (CHAR_BIT << 1) : a->deep_most;
        }
        if (a->rings.entry) a->rings.boundary = &h->lv[0].m;
    }
}

void athena_hear_end(Athena *a, HearSession *hs, size_t bulk, size_t moments, size_t spent, size_t counted) {
    Holarchy *h = &a->h;
    Rings *rings = &a->rings;
    a->spent = spent, a->counted = counted, a->bulk = bulk, a->moments = moments;
    aside_end(hs->seeing); /* the rings have heard: her place keeps the period they had */
    athena_mem_snap_end(a);
    if (rings->deferred && !a->dropped && !rings->card_only) rings_restore(rings);
    if (h->n_knowers) memcpy(h->knower, hs->was, h->n_knowers * sizeof *hs->was);
    free(hs->was), hs->was = NULL;
    a->rings_ms = hs->seen.ms, a->order_ms = hs->t1 - hs->t0, a->counters_ms = now_ms(a);
    aside_end(hs->counting), a->counters_ms = now_ms(a) - a->counters_ms;
    a->organs.rings_frames += hs->seen.frames;
    a->organs.counters_syms += hs->counted.syms;
    athena_sync_organs(a);
    port_codec_spans_free(&hs->cspans);
}

/* A new scale may name something in a previous place. The held
 * sequences contain complete units, including their separators.
 * Only the intervals between two observed occurrences of a rest
 * are eligible. Do not join places or cross a missing unit. */
static void revisit(Athena *a, size_t rest) {
    const Holarchy *h = &a->h;
    const Hold *t = &h->hold;
    Steps *s = &a->st;
    size_t width = hold_places(s->heard), *seg = nought(width+1,sizeof *seg);
    size_t *word = NULL, cap = 0;
    size_t places = t->n_place > t->here ? t->n_place : t->here+1;
    for (size_t i = 0; i < places; i++) {
        const size_t *seq = i == t->here ? t->seq : t->place[i].seq;
        size_t len = i == t->here ? t->n_seq : t->place[i].n, n = NONE;
        for (size_t j = 0; j < len; j++) {
            size_t m = holarchy_spell(h,0,seq[j],NULL,0);
            if (!m) { n = NONE; continue; }
            word = room_for(word,&cap,m,sizeof *word);
            holarchy_spell(h,0,seq[j],word,m);
            for (size_t k = 0; k < m; k++) {
                size_t x = word[k];
                if (x == rest) {
                    if (n && n != NONE) steps_ordered(s,rest,seg,n);
                    n = 0;
                } else if (x >= s->kinds || n >= width) n = NONE;
                else seg[n++] = x;
            }
        }
    }
    free(seg), free(word);
}

/* Reopen a scale only at the sitting that first kept it. This
 * never calls the ear. The reading in another order checks an
 * exact stretch at most once, irrespective of its copies. */
void athena_weigh(Athena *a) {
    Steps *s = &a->st;
    if (s->reading) refuse("a scale learned in a frozen reading");
    if (a->n_verified && !a->consolidating) athena_verified_consolidate(a);
    steps_weigh(s);
    if (a->budget) steps_compact(s);
    if (a->h.n > 1) {
        CosetModalFeed modal = {0};
        const CosetModalFeed *mp = NULL;
        if (a->made.sight && a->membrane.chart.levels && a->membrane.n_protos && a->membrane.episodes) {
            membrane_gram_refresh(&a->membrane);
            modal = (CosetModalFeed){
                .n_protos = a->membrane.n_protos,
                .episodes = a->membrane.episodes,
                .proto_ep_cnt = a->membrane.proto_ep_cnt,
                .proto_gram = a->membrane.proto_gram,
                .proto_gram_stride = a->membrane.max_protos,
                .proto_one = CONTACT_ONE,
                .unit_modal = athena_unit_modal,
                .unit_spell = athena_unit_spell,
                .ctx = a
            };
            mp = &modal;
        }
        (void)holarchy_rebuild_cosets(&a->h, mp);
        size_t coset_cap = (size_t)1 << (CHAR_BIT + (1 << 1) + 1);
        if (a->budget && a->h.coset_m.n_v > coset_cap)
            simplex_compact(&a->h.coset_m, coset_cap);
        if (a->budget && a->h.scope_m.n_v > coset_cap)
            simplex_compact(&a->h.scope_m, coset_cap);
        unit_age_train_hold(&a->unit_age);
    }
    shape_weigh(&a->shape);
    if (a->budget) shape_compact(&a->shape);
    if (a->h.hold.grow_owed) hold_grow(&a->h.hold);
    if (a->h.res.enabled) resonance_rebuild(&a->h);
    if (!s->calibrated || !a->bulk || !a->h.n || a->bulk > s->heard) return;
    for (size_t r = 0; r < s->kinds; r++) {
        size_t code = steps_scale(s,r);
        if (code != NONE && s->tries[code].kept_at > s->heard-a->bulk) revisit(a,r);
    }
}

void athena_hear_places(Athena *a, const unsigned char *buf, size_t bulk) {
    Holarchy *h = &a->h;
    size_t places = a->made.places;
    bool sight = a->made.sight, bare = a->made.bare;
    if (a->line) a->st.rest_sym = a->line;
    if (places > 1) for (size_t k = 0; k < places; k++) shape_reset_place(&a->shape, k);
    PortCodecConfig ccfg = {.first = a->made.first, .kinds = a->made.kinds, .sight = sight};
    HearSession hs = {0};
    port_codec_segment(buf, bulk, &ccfg, &hs.cspans);
    unsigned char *packed = NULL;
    const unsigned char *work_buf = buf;
    size_t work_len = bulk;
    if (hs.cspans.sensory_bytes || hs.cspans.binary_bytes) packed = port_codec_pack_non_sensory(buf, &hs.cspans, &work_len), work_buf = packed;

    athena_hear_begin(a, &hs, buf, bulk, work_len, false, false, false);
    size_t used = hs.used;
    size_t *place = malloc(places * sizeof *place), *sym = malloc(places * sizeof *sym), most = 0, *at = malloc((places + 1) * sizeof *at);
    for (size_t k = 0; k <= places; k++) {
        size_t x = k < used ? k * work_len / used : work_len, end = k + 1 < used ? (k + 1) * work_len / used : work_len, y = x;
        while (a->line && y > 0 && y < end && work_buf[y - 1] != a->line) y++;
        at[k] = y < end ? y : x;
    }
    for (size_t k = 0; k < places; k++) most = at[k + 1] - at[k] > most ? at[k + 1] - at[k] : most;
    if (a->card && work_len) holarchy_lay(h, a->card);
    size_t spent = 0, counted = 0, W = hold_lg((size_t)1 << (SPAN_PLACES >> 1)), from = 0;
    memset(&a->hear_mob, 0, sizeof a->hear_mob);
    if (a->load_from) {
        FILE *lf = fopen(a->load_from, "rb");
        if (!lf || fread(&from, sizeof from, 1, lf) != 1) refuse("a holarchy to load");
        holarchy_load(h, lf), fclose(lf), from++;
    }
    for (size_t t = from; t < most; t++) {
        size_t m = 0;
        for (size_t k = 0; k < places; k++)
            if (at[k] + t < at[k + 1]) place[m] = k, sym[m++] = work_buf[at[k] + t];
        size_t was_ms = now_ms(a), was_cls = h->hold.n_cls, was_reads = a->reg.reads, was_kept = a->st.n_kept, was_heard = a->st.heard;
        holarchy_moment(h, m, place, sym);
        size_t took = now_ms(a) - was_ms;
        if (a->log && hold_places(took) >= HOLD_FRACTION)
            fprintf(a->log, "athena: moment %zu took %zu ms: the hold's classes %zu to %zu, the binder's cuts read %zu to %zu, the steps' kept tries %zu to %zu\n",
                    t, took, was_cls, h->hold.n_cls, was_reads, a->reg.reads, was_kept, a->st.n_kept);
        if (a->stop && atomic_load(a->stop) && t > from && (now_ms(a) - hs.t1) * (most - t - 1) / (t + 1 - from) > a->stop_within) {
            a->dropped = true, atomic_store(&hs.cancel, true);
            break;
        }
        bool compacted = athena_economy_step(a);
        if (a->save_to && t == a->save_at) {
            FILE *sf = fopen(a->save_to, "wb");
            if (!sf || fwrite(&t, sizeof t, 1, sf) != 1) refuse("a holarchy to save");
            holarchy_save(h, sf), fclose(sf);
            if (a->log) fprintf(a->log, "saved after moment %zu to %s\n", t, a->save_to);
            exit(0);
        }
        size_t wave0 = h->lv[0].m.wave;
        for (size_t i = 0; t >= most >> 1 && i < m; i++, counted++) {
            size_t fl = h->lv[0].out[i].flow;
            spent += fl ? W - hold_lg(fl) : W + ((size_t)1 << HOLD_FRACTION);
            size_t k = place[i];
            size_t ph = t ? carto_sym_phase(h, work_buf[at[k] + t - 1]) : CARTO_PHASE_REST;
            carto_hear_bulk(&a->hear_mob, fl, wave0, ph);
        }
        if ((t + 1) % ((most >> (1 << (1 << 1))) + 1) == 0) {
            if (bare && a->budget && a->log)
                fprintf(a->log, "heard to moment %zu of %zu in %zu ms, vertices %zu and %zu\n", t + 1, most, now_ms(a) - hs.t1, h->lv[0].m.n_v, h->n > 1 ? h->lv[1].m.n_v : 0);
            if (a->progress) a->progress(a, t + 1, most);
        }
        size_t held = a->held_most && a->log ? a->held_most() : 0;
        if (held > a->held_told + (a->held_told >> ((1 << 1) | 1)))
            fprintf(a->log, "athena: moment %zu raised the cores' memory at most to %zu MB in %zu ms (vertices %zu and %zu%s; the steps heard %zu to %zu)\n",
                    t, held, now_ms(a) - was_ms, h->lv[0].m.n_v, h->n > 1 ? h->lv[1].m.n_v : 0, compacted ? ", compacted" : "", was_heard, a->st.heard),
                a->held_told = held;
    }
    athena_hear_grow(a);
    if (a->budget && !a->dropped && !a->st.reading) {
        size_t min_keep = (size_t)1 << (CHAR_BIT + (CHAR_BIT >> 1) + 1);
        size_t keep_target = h->lv[0].m.steps >> (CHAR_BIT + (1 << 1));
        if (keep_target < min_keep) keep_target = min_keep;
        if (keep_target > a->budget) keep_target = a->budget;
        bool did_c = holarchy_condense(h, min_keep) > 0;
        if (h->lv[0].m.n_v > keep_target) {
            holarchy_compact(h, keep_target);
            did_c = true;
        }
        if (did_c) {
            steps_compact(&a->st);
            resonance_invalidate(&h->res);
        }
    }
    free(at), free(packed);
    a->places_ms = now_ms(a) - hs.t1;
    if (a->card && !a->dropped && !(bare && a->budget)) holarchy_lay(h, NULL);
    free(place), free(sym);
    if (!bare && !a->dropped && hs.cspans.binary_bytes)
        for (size_t k = 0; k < hs.cspans.n; k++)
            if (hs.cspans.span[k].kind == CODEC_BINARY)
                shape_observe_binary(&a->shape, buf + hs.cspans.span[k].start, hs.cspans.span[k].len);
    athena_hear_end(a, &hs, bulk, most, spent, counted);
}

/* The state can exceed half the host allowance. Reclaim the
 * prefix as each large part reaches its destination. Otherwise the
 * kernel charges a second copy of the instance while it is loading.
 * The file being written remains private until the final sync. */
static void consumed(Io *io) {
    FILE *f = io->file;
    if (fileno(f) < 0) return;
    off_t at = ftello(f);
    if (at <= (off_t)0) return;
    if (io->out) {
        if (fflush(f)) refuse("a state prefix");
        if (fdatasync(fileno(f))) return; /* final fsync in athena_save */
    }
    (void)posix_fadvise(fileno(f), (off_t)0, at, POSIX_FADV_DONTNEED);
}

static void passed_out(void *file) { consumed(&(Io){file, true}); } /* her levels written a part at a time, each let go: written
                                                                   * whole before, they lay 6.5 GB in the run's charge beside her */
static void passed_in(void *file) { consumed(&(Io){file, false}); }

void athena_io(Io *io, Athena *a) {
    Made m = a->made;
    if (io->out) m.levels = a->h.n, athena_sync_organs(a);
    char tag[] = ATHENA_FORMAT;
    io_bytes(io, tag, sizeof tag);
    if (memcmp(tag, ATHENA_FORMAT, sizeof tag)) refuse("an unknown instance format (expected " ATHENA_FORMAT ")");
    a->loaded_format = ATHENA_FORMAT;
    IoChunk ck = io_chunk_begin(io, "header");
    size_t *word[] = {&m.levels, &m.places, &m.kinds, &m.first};
    bool *truth[] = {&m.sight, &m.bound, &m.bare};
    for (size_t i = 0; i < sizeof word / sizeof *word; i++) io_size(io, word[i]);
    for (size_t i = 0; i < sizeof truth / sizeof *truth; i++) io_bool(io, truth[i]);
    if (!m.levels || m.kinds != a->made.kinds || m.first != a->made.first || m.sight != a->made.sight ||
        m.bound != a->made.bound || m.bare != a->made.bare)
        refuse("a state of an Athena made otherwise");
    if (!io->out) a->made.levels = m.levels;
    size_t saved_places = m.places;
    io_size(io, &a->budget), io_size(io, &a->deep_most), io_size(io, &a->line), io_bool(io, &a->hers);
    if (!io->out) athena_bound(a, a->budget, a->deep_most);
    io_size(io, &a->ledger_n), io_fixed(io, &a->ledger, a->ledger_n, 1); /* what she has heard */
    io_chunk_end(io, ck);
    ck = io_chunk_begin(io, "organs");
    for (size_t i = 0; i < CODEC_KINDS; i++) io_size(io, &a->organs.codec_bytes[i]);
    size_t *ow[] = {&a->organs.rings_frames, &a->organs.counters_syms, &a->organs.binder_cuts,
                    &a->organs.steps_seen, &a->organs.shape_seen, &a->organs.l2_closed, &a->organs.l3_closed};
    for (size_t i = 0; i < sizeof ow / sizeof *ow; i++) io_size(io, ow[i]);
    io_chunk_end(io, ck);
    bool told = io->out && a->organ;
    if (told) a->organ(a, io->file, "levels");
    ck = io_chunk_begin(io, "levels");
    a->h.passed = io->out ? passed_out : passed_in;
    if (io->out) athena_unlay(a), rings_settle(&a->rings), holarchy_save(&a->h, io->file);
    else {
        for (size_t i = 0; i < a->h.n; i++) a->h.lv[i].m.read_tables = a->st.reading;
        holarchy_load(&a->h, io->file);
    }
    a->h.passed = NULL;
    io_chunk_end(io, ck);
    consumed(io);
    if (!io->out) athena_bound(a, a->budget, a->deep_most);
    if (a->rings.entry) a->rings.boundary = &a->h.lv[0].m;
    a->h.lv[0].m.resolved = a->st.calibrated;
    for (size_t k = 0; k < a->h.n; k++) a->h.lv[k].m.unified = a->st.calibrated;
    if (!io->out && a->made.sight) a->cs.banded = a->h.lv[0].m.banded;
    if (told) a->organ(a, io->file, "counters");
    ck = io_chunk_begin(io, "counters");
    counters_io(io, &a->cs);
    io_chunk_end(io, ck);
    if (told) a->organ(a, io->file, "steps");
    ck = io_chunk_begin(io, "steps");
    steps_io(io, &a->st);
    io_chunk_end(io, ck);
    consumed(io);
    if (told) a->organ(a, io->file, "mouth");
    ck = io_chunk_begin(io, "mouth");
    if (io->out) simplex_save(&a->mouth, io->file);
    else simplex_load(&a->mouth, io->file);
    io_chunk_end(io, ck);
    if (told) a->organ(a, io->file, "figures");
    ck = io_chunk_begin(io, "rings");
    rings_io(io, &a->rings);
    io_chunk_end(io, ck);
    consumed(io);
    if (a->made.sight) {
        if (a->hearing != &a->comparisons || a->rings.entry != &a->entrances)
            refuse("a laboratory reader in an instance");
        if (told) a->organ(a, io->file, "comparisons");
        ck = io_chunk_begin(io, "hearing");
        hearing_io(io, a->hearing);
        cadence_io(io, &a->entrances);
        io_chunk_end(io, ck);
    }
    if (told) a->organ(a, io->file, "binder");
    ck = io_chunk_begin(io, "binder");
    holarchy_registers_io(io, &a->reg);
    io_chunk_end(io, ck);
    if (!io->out && (a->reg.settled || a->reg.any) && a->reg.rest && a->reg.kinds) {
        size_t K = a->reg.kinds;
        bool any_rest = false;
        for (size_t b = 0; b < K && !any_rest; b++) any_rest = a->reg.rest[b];
        if (any_rest) {
            bool stack_m[(size_t)1 << CHAR_BIT];
            bool *mask = K <= ((size_t)1 << CHAR_BIT) ? stack_m : nought(K, sizeof *mask);
            for (size_t b = 0; b < K; b++) mask[b] = a->reg.rest[b];
            if (a->st.rest_sym < K) mask[a->st.rest_sym] = true;
            if (a->line && a->line < K) mask[a->line] = true;
            steps_filter_rests(&a->st, mask, K);
            if (mask != stack_m) free(mask);
        }
    }
    if (a->made.sight) {
        if (told) a->organ(a, io->file, "membrane");
        ck = io_chunk_begin(io, "membrane");
        membrane_io(io, &a->membrane);
        io_chunk_end(io, ck);
    }
    if (told) a->organ(a, io->file, "cosets");
    ck = io_chunk_begin(io, "cosets");
    coset_io(io, &a->h.cosets);
    io_chunk_end(io, ck);
    if (told) a->organ(a, io->file, "coset_m");
    ck = io_chunk_begin(io, "coset_m");
    if (io->out) simplex_save(&a->h.coset_m, io->file), simplex_save(&a->h.scope_m, io->file);
    else simplex_load(&a->h.coset_m, io->file), simplex_load(&a->h.scope_m, io->file);
    io_size(io, &a->h.coset_last), io_bool(io, &a->h.coset_escape);
    holarchy_scope_io(io, &a->h);
    holarchy_quot_io(io, &a->h);
    io_chunk_end(io, ck);
    if (!io->out) a->h.coset_prev = NONE;
    if (told) a->organ(a, io->file, "resonance");
    ck = io_chunk_begin(io, "resonanc");
    resonance_io(io, &a->h);
    io_chunk_end(io, ck);
    if (told) a->organ(a, io->file, "unit_age");
    ck = io_chunk_begin(io, "unit_age");
    unit_age_io(io, &a->unit_age);
    io_chunk_end(io, ck);
    if (told) a->organ(a, io->file, "bcodec");
    ck = io_chunk_begin(io, "bcodec");
    shape_codec_io(io, &a->shape);
    io_chunk_end(io, ck);
    if (told) a->organ(a, io->file, "shapes");
    ck = io_chunk_begin(io, "shapes");
    shape_io(io, &a->shape);
    io_chunk_end(io, ck);
    if (!io->out && saved_places != a->made.places && !a->st.reading) {
        holarchy_adapt_places(&a->h, saved_places, a->made.places);
        if (!a->made.bare) steps_separate(&a->st);
        athena_bound(a, a->budget, a->deep_most);
    }
    if (told) a->organ(a, io->file, NULL);
}

static size_t io_buf_bytes(void) {
    return (size_t)1 << IO_BUF_SHIFT; /* 4 MiB */
}

void athena_save(Athena *a, const char *path) {
    if (a->h.hold.grow_owed) hold_grow(&a->h.hold);
    holarchy_share(&a->h);
    size_t n = strlen(path) + sizeof ".part";
    char *beside = malloc(n);
    snprintf(beside, n, "%s.part", path);
    FILE *f = fopen(beside, "wb");
    if (!f) refuse("a state's file");
    size_t bsz = io_buf_bytes();
    char *iobuf = malloc(bsz);
    if (iobuf) (void)setvbuf(f, iobuf, _IOFBF, bsz);
    athena_io(&(Io){f, true}, a);
    if (fflush(f) || fsync(fileno(f))) refuse("a state written whole");
    (void)posix_fadvise(fileno(f), (off_t)0, (off_t)0, POSIX_FADV_DONTNEED); /* its pages let go from the cores' cache, written: a run's memory
                                                               * counts them (12.7 GB of her state at 1.9 GB heard) */
    if (fclose(f) || rename(beside, path)) refuse("a state written whole");
    free(iobuf), free(beside);
    if (a->n_verified) {
        size_t rn = strlen(path) + sizeof ".ring";
        char *rp = malloc(rn);
        snprintf(rp, rn, "%s.ring", path);
        FILE *rf = fopen(rp, "wb");
        if (rf) {
            Io rio = {rf, true};
            io_size(&rio, &a->n_verified), io_size(&rio, &a->verified_bytes);
            if (a->n_verified) io_fixed(&rio, &a->verified_off, a->n_verified + 1, sizeof *a->verified_off);
            if (a->verified_bytes) io_fixed(&rio, &a->verified_buf, a->verified_bytes, 1);
            io_size(&rio, &a->verified_consolidated);
            fclose(rf);
        }
        free(rp);
    }
}

void athena_load(Athena *a, const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) refuse("a state to read");
    size_t bsz = io_buf_bytes();
    char *iobuf = malloc(bsz);
    if (iobuf) (void)setvbuf(f, iobuf, _IOFBF, bsz);
    athena_io(&(Io){f, false}, a);
    if (fgetc(f) != EOF) refuse("a state with more than her in it");
    (void)posix_fadvise(fileno(f), (off_t)0, (off_t)0, POSIX_FADV_DONTNEED); /* and read */
    fclose(f);
    free(iobuf);
    size_t rn = strlen(path) + sizeof ".ring";
    char *rp = malloc(rn);
    snprintf(rp, rn, "%s.ring", path);
    FILE *rf = fopen(rp, "rb");
    if (rf) {
        Io rio = {rf, false};
        free(a->verified_buf), free(a->verified_off);
        a->verified_buf = NULL, a->verified_off = NULL, a->verified_cap = a->verified_off_cap = 0;
        io_size(&rio, &a->n_verified), io_size(&rio, &a->verified_bytes);
        if (a->n_verified) io_fixed(&rio, &a->verified_off, a->n_verified + 1, sizeof *a->verified_off), a->verified_off_cap = a->n_verified + 1;
        if (a->verified_bytes) io_fixed(&rio, &a->verified_buf, a->verified_bytes, 1), a->verified_cap = a->verified_bytes;
        size_t cons = 0;
        if (fread(&cons, sizeof cons, 1, rf) == 1 && cons <= a->n_verified) a->verified_consolidated = cons;
        else a->verified_consolidated = a->n_verified;
        fclose(rf);
    }
    free(rp);
}

void athena_bound(Athena *a, size_t budget, size_t deep) {
    a->budget = budget, a->deep_most = deep;
    size_t l0_cap = CHAR_BIT << 1;
    for (size_t k = 0; k < a->h.n; k++)
        a->h.lv[k].m.deep_most = (!k && a->h.n > 1 && deep > l0_cap) ? l0_cap : deep;
    size_t places = a->made.places ? a->made.places : 1;
    if (budget) {
        size_t share = budget / places >> 1 >> 1 >> 1;
        size_t deep_b = hold_places(budget);
        size_t cap_l = hold_product(deep_b, deep_b, "lend cap");
        size_t arch_cap = (size_t)1 << ((CHAR_BIT << 1) + 1);
        a->h.lend_most = share < cap_l ? share : cap_l;
        size_t str_cap = (size_t)1 << (CHAR_BIT - (1 << 1));
        a->h.hold.window = a->h.lend_most << 1 << 1;
        a->h.stretch_most = a->h.hold.window < str_cap ? a->h.hold.window : str_cap;
        a->h.hold.archive_room = (budget >> 1) < arch_cap ? (budget >> 1) : arch_cap;
        a->h.hold.whole = a->h.here;
    } else {
        a->h.lend_most = a->h.stretch_most = a->h.hold.window = a->h.hold.archive_room = 0;
    }
    if (a->st.calibrated) {
        /* The number of finest distinctions is limited by room, not
         * by the length of a training file. A contact has two counts
         * while a price keeps both clocks and both histories. */
        size_t block = budget ? 1 + budget/(SPAN_PLACES >> 1) : 0;
        a->entrances.rate.limit = block;
    }
}

void athena_hear(Athena *a, size_t symbol) {
    if (a->line && a->st.rest_sym == NONE) a->st.rest_sym = a->line;
    if (a->made.sight && a->sees.self && a->organs.codec_bytes[CODEC_SENSORY] > 0 && (symbol - a->made.first < a->made.kinds)) {
        if (a->h.asking) (a->sees.heed ? a->sees.heed : a->sees.follow)(a->sees.self, symbol);
        else a->sees.hear(a->sees.self, symbol);
        return;
    }
    Card *laid = (a->h.asking && a->h.n && a->h.lv[0].m.laid.parent_card) ? a->h.lv[0].m.laid.parent_card : NULL;
    if (laid) holarchy_lay(&a->h, NULL);
    holarchy_hear(&a->h, symbol);
    if (!a->made.bare && !a->h.asking) a->organs.counters_syms++;
    if (a->h.asking && a->h.res.enabled && !a->pins_suppressed && !a->h.rollout_probe) {
        if (a->pins_reset_gen != a->h.res.reset_gen) pin_stack_reset(&a->live_pins), a->pins_reset_gen = a->h.res.reset_gen;
        pin_stack_observe(&a->live_pins, a, symbol, false);
    }
    if (laid) holarchy_lay(&a->h, laid);
}

size_t athena_say(Athena *a) {
    if (a->made.sight && a->rings.n_ring && a->rings.n_figure &&
        (a->rings.saying != NONE || rings_place(&a->rings) != 0 || a->rings.closed != NONE)) {
        size_t tilt[OCTETS] = {0}, state = 0;
        if (athena_sees_says(a, tilt, OCTETS, &state)) {
            if (rings_place(&a->rings) != 0) {
                size_t p_tot = 0;
                for (size_t k = 0; k < a->made.kinds && a->made.first + k < OCTETS; k++) p_tot += tilt[a->made.first + k];
                if (p_tot) {
                    size_t sym = a->made.first + simplex_pick_of(&a->mouth, tilt + a->made.first, a->made.kinds);
                    a->sees.follow(a->sees.self, sym);
                    return sym;
                }
            } else if (a->rings.closed != NONE) {
                size_t tot = 0;
                for (size_t x = 0; x < OCTETS; x++) tot += tilt[x];
                if (tot) {
                    size_t sym = simplex_pick_of(&a->mouth, tilt, OCTETS);
                    a->sees.follow(a->sees.self, sym);
                    return sym;
                }
            }
        }
    }
    Card *laid = (a->h.n && a->h.lv[0].m.laid.parent_card) ? a->h.lv[0].m.laid.parent_card : NULL;
    if (laid) holarchy_lay(&a->h, NULL);
    bool live = a->h.asking && a->h.res.enabled && !a->pins_suppressed && !a->h.rollout_probe;
    if (live) {
        if (a->pins_reset_gen != a->h.res.reset_gen) pin_stack_reset(&a->live_pins), a->pins_reset_gen = a->h.res.reset_gen;
        if (a->live_pins.chiral_open && a->h.res.live_ready && a->h.res.n_coarse_ops && a->h.n && a->h.lv[0].m.n_ports) {
            size_t np = a->h.lv[0].m.n_ports, *drv = nought(np + 1, sizeof *drv), sym = NONE;
            if (holarchy_probe_drive(&a->h, drv, np + 1) == np && pin_stack_apply_drive(&a->live_pins, a, drv, np)) {
                size_t py = simplex_pick_of(&a->h.lv[0].m, drv, np);
                sym = (py < np && drv[py]) ? a->h.lv[0].m.port_sym[py] : NONE;
            }
            free(drv);
            if (sym != NONE) {
                Choice ch = {.symbol = sym};
                holarchy_clamp(&a->h, &ch);
                pin_stack_observe(&a->live_pins, a, sym, true);
                if (laid) holarchy_lay(&a->h, laid);
                return sym;
            }
        }
    }
    size_t sym = holarchy_say(&a->h);
    if (live && sym != NONE) pin_stack_observe(&a->live_pins, a, sym, true);
    if (laid) holarchy_lay(&a->h, laid);
    return sym;
}

bool athena_verified_record(Athena *a, const unsigned char *prompt, size_t pl, const unsigned char *reply, size_t rl) {
    if (!a || !prompt || !reply || !pl || !rl) return false;
    size_t tot = pl + rl, ring_max = (size_t)1 << VERIFIED_RING_SHIFT; /* 1 MiB */
    if (tot > ring_max) return false;
    for (size_t i = 0; i < a->n_verified; i++) {
        size_t s = a->verified_off[i], len = a->verified_off[i + 1] - s;
        if (len == tot && !memcmp(a->verified_buf + s, prompt, pl) && !memcmp(a->verified_buf + s + pl, reply, rl))
            return false;
    }
    while (a->n_verified && a->verified_bytes + tot > ring_max) {
        size_t drop = a->verified_off[1] - a->verified_off[0];
        memmove(a->verified_buf, a->verified_buf + drop, a->verified_bytes - drop);
        a->verified_bytes -= drop;
        for (size_t i = 0; i < a->n_verified; i++) a->verified_off[i] = a->verified_off[i + 1] - drop;
        a->n_verified--;
        if (a->verified_consolidated) a->verified_consolidated--;
    }
    if (!a->n_verified) {
        a->verified_off = room_for(a->verified_off, &a->verified_off_cap, 1 + 1, sizeof *a->verified_off);
        a->verified_off[0] = 0;
    }
    a->verified_buf = room_for(a->verified_buf, &a->verified_cap, a->verified_bytes + tot, 1);
    memcpy(a->verified_buf + a->verified_bytes, prompt, pl);
    memcpy(a->verified_buf + a->verified_bytes + pl, reply, rl);
    a->verified_bytes += tot;
    a->verified_off = room_for(a->verified_off, &a->verified_off_cap, a->n_verified + 1 + 1, sizeof *a->verified_off);
    a->verified_off[++a->n_verified] = a->verified_bytes;
    return true;
}

void athena_verified_consolidate(Athena *a) {
    if (!a || !a->n_verified || a->st.reading || a->consolidating) return;
    if (a->verified_consolidated >= a->n_verified) return;
    a->consolidating = true;
    bool was_asking = a->h.asking;
    if (was_asking) holarchy_ask(&a->h, false);
    for (size_t i = a->verified_consolidated; i < a->n_verified; i++) {
        size_t s = a->verified_off[i], e = a->verified_off[i + 1];
        holarchy_reset(&a->h);
        for (size_t j = s; j < e; j++) athena_hear(a, (size_t)a->verified_buf[j]);
        if (a->line && (e <= s || a->verified_buf[e - 1] != a->line)) athena_hear(a, a->line);
        holarchy_close(&a->h);
    }
    a->verified_consolidated = a->n_verified;
    if (was_asking) holarchy_ask(&a->h, true);
    a->consolidating = false;
}

void athena_free(Athena *a) {
    athena_unlay(a);
    free(a->knower_name), free(a->ledger), free(a->verified_buf), free(a->verified_off);
    if (a->hearing == &a->comparisons) hearing_free(a->hearing);
    membrane_free(&a->membrane);
    saying_free(&a->mem_said);
    unit_age_free(&a->unit_age);
    shape_free(&a->shape);
    pin_stack_free(&a->live_pins);
    cadence_free(&a->entrances);
    steps_free(&a->st), counters_free(&a->cs), holarchy_registers_free(&a->reg), holarchy_free(&a->h), rings_free(&a->rings), simplex_free(&a->mouth);
    card_close(a->eye);
    *a = (Athena){0};
}
