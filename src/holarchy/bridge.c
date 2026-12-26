/* bridge.c: zero-mutation age-0 Level-1 -> Level-0 PathWitness bridge.
 * Reads Level 1's active faces virtually across a pending separator via
 * simplex_visit_after(), separates ordered face provenance (v != NONE) from
 * recent-stretch provenance (v == NONE), applies the Locale unit Bayes factor
 * once per whole unit at the word boundary (Age0DoobTelescope.lean), and pools
 * drives by exact integer crossing with optional one-unit continuation and
 * one-bit fresh renewal (TransferPrice.lean) before depart() in resolve(). */
#include "holarchy/holarchy.h"
#include <stdlib.h>
#include <string.h>

static void scale_count(Count *out, const Count *c, size_t x, Count *tmp) {
    count_of(tmp, x);
    count_multiply(out, c, tmp);
}

static void split_open(BridgeSplit *p, const Count *a, const Count *b, size_t wave) {
    p->wave = wave;
    count_add(&p->sum, a, b);
    scale_count(&p->a, a, wave, &p->tmp);
    count_divide(&p->b, &p->residue, &p->a, &p->sum);
    if (p->b.n > 1) refuse("a bridge posterior larger than a register");
    p->share = p->b.n ? p->b.limb[0] : 0;
    if (p->share > wave) refuse("a bridge posterior larger than a wave");
}

static size_t split_boundary(BridgeSplit *p, size_t lower, size_t upper) {
    size_t k = p->share, w = p->wave;
    BridgeWide n = (BridgeWide)(w - k) * lower + (BridgeWide)k * upper;
    size_t q = (size_t)(n / w), r = (size_t)(n % w);
    if (!p->residue.n || lower == upper) return q;
    bool up = upper > lower;
    size_t gap = up ? upper - lower : lower - upper, need = up ? w - r : r;
    if (gap <= need) return q;
    scale_count(&p->a, &p->residue, gap, &p->tmp);
    scale_count(&p->b, &p->sum, need, &p->tmp);
    Way side = count_order(&p->a, &p->b);
    if (up && side != BELOW) return q + 1;
    if (!up && side == ABOVE) return q - 1;
    return q;
}

static void split_free(BridgeSplit *p) {
    count_free(&p->sum), count_free(&p->residue);
    count_free(&p->a), count_free(&p->b), count_free(&p->tmp);
}

static void split_pool(BridgeSplit *p, size_t n, const size_t *base, const size_t *upper, size_t *out) {
    size_t left = 0, right = 0, given = 0;
    for (size_t i = 0; i < n; i++) {
        left += base[i], right += upper[i];
        size_t b = split_boundary(p, left, right);
        if (b < given) refuse("a reversed bridge prefix");
        out[i] = b - given;
        given = b;
    }
    if (given != p->wave) refuse("a missing bridge cell");
}

static size_t slot_index(size_t key, size_t mask) {
    return (key ^ (key >> (HOLD_FRACTION >> 1))) & mask;
}

static void grow_table(BridgeSlot **tabp, size_t *capp, size_t *maskp, size_t gen) {
    size_t old_cap = *capp;
    size_t new_cap = old_cap ? (old_cap << 1) : ((size_t)1 << (HOLD_FRACTION >> 1));
    size_t mask = new_cap - 1;
    BridgeSlot *old = *tabp, *nt = nought(new_cap, sizeof *nt);
    for (size_t i = 0; i < old_cap; i++) {
        if (old[i].stamp != gen) continue;
        size_t idx = slot_index(old[i].key, mask);
        while (nt[idx].stamp == gen) idx = (idx + 1) & mask;
        nt[idx] = old[i];
    }
    free(old);
    *tabp = nt, *capp = new_cap, *maskp = mask;
}

static BridgeSlot *node_slot(FaceBridge *fb, size_t node, bool create) {
    if (!fb->node_cap) {
        if (!create) return NULL;
        grow_table(&fb->node_tab, &fb->node_cap, &fb->node_mask, fb->gen);
    } else if (create && (fb->node_used << 1) >= fb->node_cap) {
        grow_table(&fb->node_tab, &fb->node_cap, &fb->node_mask, fb->gen);
    }
    size_t idx = slot_index(node, fb->node_mask);
    for (;;) {
        BridgeSlot *e = fb->node_tab + idx;
        if (e->stamp != fb->gen) {
            if (!create) return NULL;
            e->key = node, e->stamp = fb->gen, e->a = e->b = e->c = e->d = 0;
            fb->node_used++;
            return e;
        }
        if (e->key == node) return e;
        idx = (idx + 1) & fb->node_mask;
    }
}

static BridgeSlot *unit_slot(FaceBridge *fb, size_t u) {
    if (!fb->unit_cap || (fb->unit_used << 1) >= fb->unit_cap)
        grow_table(&fb->unit_tab, &fb->unit_cap, &fb->unit_mask, fb->gen);
    size_t idx = slot_index(u, fb->unit_mask);
    for (;;) {
        BridgeSlot *e = fb->unit_tab + idx;
        if (e->stamp != fb->gen) {
            e->key = u, e->stamp = fb->gen, e->a = e->b = e->c = e->d = 0;
            fb->unit_list = room_for(fb->unit_list, &fb->unit_list_cap, fb->unit_used + 1, sizeof *fb->unit_list);
            fb->unit_list[fb->unit_used++] = u;
            return e;
        }
        if (e->key == u) return e;
        idx = (idx + 1) & fb->unit_mask;
    }
}

static BridgeSlot *unit_find(FaceBridge *fb, size_t u) {
    size_t idx = slot_index(u, fb->unit_mask);
    while (fb->unit_tab[idx].stamp == fb->gen && fb->unit_tab[idx].key != u) idx = (idx + 1) & fb->unit_mask;
    return fb->unit_tab + idx;
}

static void bridge_clear_unit(FaceBridge *fb) {
    fb->gen++;
    if (!fb->gen) {
        if (fb->node_tab) memset(fb->node_tab, 0, fb->node_cap * sizeof *fb->node_tab);
        if (fb->unit_tab) memset(fb->unit_tab, 0, fb->unit_cap * sizeof *fb->unit_tab);
        fb->gen = 1;
    }
    fb->node_used = fb->unit_used = 0;
    fb->admitted = fb->weighted_mass = 0;
    fb->ord_admitted = fb->str_admitted = fb->ord_wmass = fb->str_wmass = 0;
    fb->open = fb->blended = fb->has_ord = fb->has_str = fb->saw_word = false;
    fb->last_n = 0;
}

void bridge_reset(FaceBridge *fb) {
    bridge_clear_unit(fb);
    fb->carry_valid = false;
    fb->carry_base = fb->carry_ord = fb->carry_str = 0;
}

void bridge_free(FaceBridge *fb) {
    free(fb->node_tab), free(fb->unit_tab), free(fb->unit_list);
    free(fb->branch), free(fb->branch_str);
    free(fb->last_base), free(fb->last_guided), free(fb->last_str), free(fb->last_tmp);
    count_free(&fb->upper), count_free(&fb->lower), count_free(&fb->str_w), count_free(&fb->tmp_sum);
    split_free(&fb->split);
    memset(fb, 0, sizeof *fb);
}

static size_t cut_of(const Holarchy *h, size_t x) {
    return x < h->n_cut0 ? h->cut0[x] : CUT_FREE;
}

static size_t sep_unit_at(const Holarchy *h, size_t node) {
    if (!node) return NONE;
    const Spelling *a = h->lv[0].runs.node + node;
    return !a->parent && cut_of(h, a->sym) == CUT_SEP ? a->n : NONE;
}

static bool knower_owns(const Holarchy *h, const Simplex *s) {
    if (h->turn_read && *h->turn_read) return true;
    if (s->spell_time) return true;
    for (size_t j = 0; j < s->n_lent && j < SIMPLEX_TOLD; j++)
        if (s->lent[j].claims && !s->lent[j].escape && s->lent[j].len) return true;
    for (size_t k = 0; k < s->n_told && h->n_knowers; k++) {
        size_t slot = s->told[k];
        if (!s->lent[slot].whole) continue;
        size_t owner = (slot - SIMPLEX_TOLD) % h->n_knowers;
        if (h->knower[owner].self != h) return true;
    }
    const Registers *r = h->binder;
    if (r && r->here < r->n_reach) {
        const Reach *g = r->reach + r->here;
        bool address = g->told != NONE && !bf_has(&g->own, g->told);
        bool ended = g->hub == NONE && g->hub_at && g->composed;
        if (g->apart || address || ended || g->branches || (g->hub != NONE && g->remaining)) return true;
    }
    return false;
}

typedef unsigned _BitInt(SPAN_PLACES << 1 << 1) BridgeQuad;

static size_t unit_pair_veto_scale(const Holarchy *h, const Locale *r, const Crossing *c,
                                   size_t u, BridgeWide *cls_cache, bool *have_cache) {
    size_t one = (size_t)1 << HOLD_FRACTION, best = one, octets = (size_t)1 << CHAR_BIT;
    const Level *l = &h->lv[0];
    if (!r->edge.count || !h->n_cut0 || u >= l->n_units || !l->unit_node[u]) return one;
    const Runs *tree = &l->runs;
    size_t total = r->total[r->classes], nxt = NONE;
    for (size_t z = l->unit_node[u]; z; z = tree->node[z].parent) {
        size_t prev = tree->node[z].sym;
        if (nxt != NONE && prev < octets && nxt < octets && cut_of(h, prev) == CUT_WORD && cut_of(h, nxt) == CUT_WORD && r->edge_tot[prev]) {
            size_t base = prev * octets, tx = r->edge.total[base + nxt];
            if (tx) {
                if (!have_cache[prev]) {
                    BridgeWide cp = class_read(&r->end, prev, c->weights);
                    for (size_t x = 0; x < octets; x++)
                        if (cut_of(h, x) == CUT_WORD && r->edge.total[base + x]) cp += class_read(&r->edge, base + x, c->weights);
                    cls_cache[prev] = cp, have_cache[prev] = true;
                }
                BridgeWide cls_p = cls_cache[prev];
                if (cls_p) {
                    size_t tot_p = r->edge_tot[prev], cx = class_read(&r->edge, base + nxt, c->weights);
                    BridgeQuad num = ((BridgeQuad)cx * total + (BridgeWide)c->ground * tx) * tot_p;
                    BridgeQuad den = ((BridgeQuad)cls_p * total + (BridgeWide)c->ground * tot_p) * tx;
                    if (den) {
                        BridgeQuad ratio = num * one / den;
                        size_t r16 = ratio >= one ? one : ratio ? (size_t)ratio : 1;
                        if (r16 < best) best = r16;
                    }
                }
            }
        }
        nxt = prev;
    }
    return best;
}

static size_t unit_locale_scale(const Holarchy *h, const FaceBridge *fb, size_t u,
                                BridgeWide *cls_cache, bool *have_cache,
                                size_t *coset_cache, bool *have_coset) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    const Locale *r = h->hold.past.locale;
    const Crossing *c = &h->crossing;
    if (!r || !c->deficit || !c->earned || !fb->root_paid) return one;
    if (u >= r->units.n || !r->units.total[u]) {
        /* Transverse Coset Locale Backoff (Stage 21.A.4): when an unseen or sparse unit has zero
         * direct Locale observations, inherit the empirical-Bayes Locale ratio of its functional coset
         * before falling back to character bigram veto. */
        if (coset_cache && have_coset && h->cosets.n_cosets > 1) {
            size_t cid = coset_of(&h->cosets, u);
            if (cid != NONE && cid < h->cosets.n_cosets) {
                if (!have_coset[cid]) {
                    size_t c_tot = 0, c_hits = 0;
                    size_t e0 = h->cosets.emit_off[cid], e1 = h->cosets.emit_off[cid + 1];
                    for (size_t e = e0; e < e1; e++) {
                        size_t mu = h->cosets.emit_unit[e];
                        if (mu < r->units.n && r->units.total[mu]) {
                            c_tot += r->units.total[mu];
                            c_hits += class_read(&r->units, mu, c->weights);
                        }
                    }
                    if (c_tot) {
                        BridgeWide paid = (BridgeWide)c_hits * fb->root_total + (BridgeWide)c->ground * c_tot;
                        BridgeWide num = paid * fb->root_count * one;
                        BridgeWide den = (BridgeWide)c_tot * fb->root_paid;
                        BridgeWide ratio = den ? num / den : one;
                        BridgeWide cap = (BridgeWide)one * one;
                        if (ratio > cap) ratio = cap;
                        size_t alpha = h->hold.span;
                        if (alpha && ratio > one)
                            ratio = ((BridgeWide)c_tot * ratio + (BridgeWide)alpha * one) / ((BridgeWide)c_tot + alpha);
                        coset_cache[cid] = ratio ? (size_t)ratio : 1;
                    } else {
                        coset_cache[cid] = 0;
                    }
                    have_coset[cid] = true;
                }
                if (coset_cache[cid]) return coset_cache[cid];
            }
        }
        return unit_pair_veto_scale(h, r, c, u, cls_cache, have_cache);
    }
    size_t n = r->units.total[u];
    size_t hits = class_read(&r->units, u, c->weights);
    BridgeWide paid = (BridgeWide)hits * fb->root_total + (BridgeWide)c->ground * n;
    BridgeWide num = paid * fb->root_count * one;
    BridgeWide den = (BridgeWide)n * fb->root_paid;
    if (!den) return one;
    BridgeWide ratio = num / den;
    BridgeWide cap = (BridgeWide)one * one;
    if (ratio > cap) ratio = cap;
    size_t alpha = h->hold.span;
    if (alpha && ratio > one)
        ratio = ((BridgeWide)n * ratio + (BridgeWide)alpha * one) / ((BridgeWide)n + alpha);
    return ratio ? (size_t)ratio : 1;
}

typedef struct {
    const Holarchy *h;
    FaceBridge *fb;
    bool words_only;
} VisitCtx;

static void visit_unit(void *ctx, size_t v, size_t u, size_t cells) {
    VisitCtx *vc = ctx;
    const Holarchy *h = vc->h;
    FaceBridge *fb = vc->fb;
    const Level *l = &h->lv[0];
    size_t octets = (size_t)1 << CHAR_BIT;
    if (u >= l->n_units || !l->unit_node[u]) return;
    size_t at = l->unit_node[u];
    const Spelling *leaf = l->runs.node + at;
    bool is_sep = !leaf->parent && cut_of(h, leaf->sym) == CUT_SEP;
    if (is_sep && (vc->words_only || v == NONE)) return;
    if (!is_sep) {
        for (size_t x = at; x; x = l->runs.node[x].parent) {
            size_t sym = l->runs.node[x].sym;
            if (sym >= octets || cut_of(h, sym) != CUT_WORD) return;
        }
    } else if (leaf->sym >= octets) return;
    fb->admitted += cells;
    BridgeSlot *ue = unit_slot(fb, u);
    if (v != NONE) {
        ue->a += cells;
        fb->ord_admitted += cells;
    } else {
        ue->b += cells;
        fb->str_admitted += cells;
    }
    ue->c = at;
}

static void finalize_units(const Holarchy *h, FaceBridge *fb, BridgeWide *eff_ord, BridgeWide *eff_str) {
    const Level *l = &h->lv[0];
    size_t one = (size_t)1 << HOLD_FRACTION;
    BridgeWide m2_o = 0, m2_s = 0, cls_cache[(size_t)1 << CHAR_BIT];
    bool have_cache[(size_t)1 << CHAR_BIT] = {0};
    size_t nc = h->cosets.n_cosets > 1 ? h->cosets.n_cosets : 0;
    size_t *coset_cache = nc ? nought(nc, sizeof *coset_cache) : NULL;
    bool *have_coset = nc ? nought(nc, sizeof *have_coset) : NULL;
    for (size_t idx = 0; idx < fb->unit_used; idx++) {
        size_t u = fb->unit_list[idx];
        BridgeSlot *ue = unit_find(fb, u);
        size_t at = (size_t)ue->c, scale = unit_locale_scale(h, fb, u, cls_cache, have_cache, coset_cache, have_coset);
        if (ue->a) {
            BridgeWide w = (ue->a * scale) / one;
            if (!w) w = 1;
            fb->ord_wmass += w, m2_o += w * scale;
            node_slot(fb, at, true)->b += w;
            for (size_t x = at; x; x = l->runs.node[x].parent) node_slot(fb, x, true)->a += w;
            node_slot(fb, 0, true)->a += w;
        }
        if (ue->b) {
            BridgeWide w = (ue->b * scale) / one;
            if (!w) w = 1;
            fb->str_wmass += w, m2_s += w * scale;
            node_slot(fb, at, true)->d += w;
            for (size_t x = at; x; x = l->runs.node[x].parent) node_slot(fb, x, true)->c += w;
            node_slot(fb, 0, true)->c += w;
        }
    }
    free(coset_cache), free(have_coset);
    fb->weighted_mass = fb->ord_wmass + fb->str_wmass;
    BridgeWide eo = m2_o ? (fb->ord_wmass * fb->ord_wmass * one) / m2_o : 0;
    BridgeWide es = m2_s ? (fb->str_wmass * fb->str_wmass * one) / m2_s : 0;
    *eff_ord = eo > fb->ord_admitted ? fb->ord_admitted : eo;
    *eff_str = es > fb->str_admitted ? fb->str_admitted : es;
}

typedef struct {
    const Holarchy *h;
    VisitCtx *vc;
    size_t cur1, res_ord, res_str, wave;
} PhraseCtx;

/* Recursive Level-2 -> Level-1 -> Age-0 FaceBridge phrase projection (Stage 23.3):
 * projects active Level-2 multi-word phrases through Level-1's phrase spelling tree
 * strictly conditioned on current prefix cur1, scaled by Level-1's residual escape wave
 * so total wave across Level 1 + Level 2 conserves W = 2^32. */
static void visit_phrase(void *ctx, size_t v2, size_t u2, size_t cells) {
    const PhraseCtx *pc = ctx;
    const Holarchy *h = pc->h;
    const Level *L1 = &h->lv[1];
    if (u2 >= L1->n_units || !L1->unit_node[u2] || !pc->wave) return;
    size_t res = v2 != NONE ? pc->res_ord : pc->res_str;
    if (!res) return;
    size_t scaled = (size_t)(((BridgeWide)cells * res) / pc->wave);
    if (!scaled) return;
    const Runs *r1 = &L1->runs;
    size_t node = L1->unit_node[u2];
    size_t word_u = NONE;
    if (pc->cur1) {
        size_t child = NONE;
        for (size_t x = node; x; x = r1->node[x].parent) {
            if (x == pc->cur1) { word_u = child != NONE ? r1->node[child].sym : NONE; break; }
            child = x;
        }
        if (word_u == NONE) return;
    } else {
        size_t first = 0;
        for (size_t x = node; x; x = r1->node[x].parent) first = x;
        if (first) word_u = r1->node[first].sym;
    }
    if (word_u != NONE) {
        VisitCtx wvc = *pc->vc;
        wvc.words_only = true;
        visit_unit(&wvc, v2 != NONE ? 1 : NONE, word_u, scaled);
    }
}

static size_t tilt_weight(size_t fresh, size_t carry, size_t wave) {
    if (!fresh) return 0;
    size_t v = (size_t)(((BridgeWide)fresh * (carry ? carry : 1)) / (wave ? wave : 1));
    return v ? v : 1;
}

void bridge_prepare(Holarchy *h) {
    FaceBridge *fb = &h->bridge;
    Simplex *m = &h->lv[0].m;
    fb->blended = false;
    if (!h->voiced || h->n <= 1 || !h->n_cut0 || !m->resolved || m->plain || m->laid.card || h->lv[1].m.laid.card) {
        fb->open = false, fb->carry_valid = false;
        return;
    }
    if (knower_owns(h, m)) {
        fb->open = false, fb->carry_valid = false;
        return;
    }
    size_t at = h->lv[0].places[h->here].at;
    size_t sep_u = sep_unit_at(h, at);
    if (at && sep_u == NONE) return;

    bridge_clear_unit(fb);
    fb->root_paid = 0, fb->root_count = 0, fb->root_total = 0;
    if (h->hold.past.locale && h->crossing.deficit && h->crossing.earned) {
        const Locale *r = h->hold.past.locale;
        const Crossing *c = &h->crossing;
        fb->root_total = r->total[r->classes];
        fb->root_count = r->through.total[0];
        size_t rhits = class_read(&r->through, 0, c->weights);
        fb->root_paid = (BridgeWide)rhits * fb->root_total + (BridgeWide)c->ground * fb->root_count;
    }

    const Simplex *up = &h->lv[1].m;
    size_t pending = !at ? NONE : sep_u;
    VisitCtx vc = {h, fb, false};
    (void)simplex_visit_after(up, pending, false, true, visit_unit, &vc);
    if (h->n > 1 + 1 && !h->lv[1 + 1].m.laid.card && h->lv[1 + 1].m.n_ports) {
        size_t w1 = up->wave;
        size_t ro = w1 > fb->ord_admitted ? w1 - (size_t)fb->ord_admitted : 0;
        BridgeWide tot1 = fb->ord_admitted + fb->str_admitted;
        size_t rs = w1 > tot1 ? w1 - (size_t)tot1 : 0;
        if (ro || rs) {
            const Level *L1 = &h->lv[1];
            const Simplex *p2 = &h->lv[1 + 1].m;
            size_t at1 = L1->places[h->here].at;
            size_t cur1 = pending != NONE ? runs_find(&L1->runs, at1, pending) : at1;
            if (cur1 != NONE) {
                PhraseCtx pc = {h, &vc, cur1, ro, rs, w1};
                (void)simplex_visit_after(p2, NONE, false, true, visit_phrase, &pc);
                if (cur1 && L1->runs.node[cur1].n != NONE) {
                    PhraseCtx pc2 = {h, &vc, 0, ro, rs, w1};
                    (void)simplex_visit_after(p2, L1->runs.node[cur1].n, false, true, visit_phrase, &pc2);
                }
            } else if (at1 && L1->runs.node[at1].n != NONE) {
                size_t p_node = runs_find(&L1->runs, 0, pending);
                if (p_node != NONE) {
                    PhraseCtx pc2 = {h, &vc, p_node, ro, rs, w1};
                    (void)simplex_visit_after(p2, L1->runs.node[at1].n, false, true, visit_phrase, &pc2);
                }
            }
        }
    }
    BridgeWide eo = 0, es = 0;
    if (fb->unit_used) finalize_units(h, fb, &eo, &es);
    size_t wave = up->wave;
    size_t ko = eo > wave ? wave : (size_t)eo;
    size_t ks = es > wave ? wave : (size_t)es;
    if (!ko && !ks) {
        fb->carry_valid = false;
        return;
    }
    fb->has_ord = ko != 0, fb->has_str = ks != 0;
    if (fb->carry_valid) {
        size_t ib = tilt_weight(wave, fb->carry_base, wave);
        size_t io = tilt_weight(ko, fb->carry_ord, wave);
        size_t is = tilt_weight(ks, fb->carry_str, wave);
        BridgeWide zf = (BridgeWide)wave + ko + ks, zi = (BridgeWide)ib + io + is;
        size_t fb_w = (size_t)(((BridgeWide)wave * wave) / zf);
        size_t fo_w = ko ? (size_t)(((BridgeWide)ko * wave) / zf) : 0;
        size_t fs_w = ks ? (size_t)(((BridgeWide)ks * wave) / zf) : 0;
        size_t gb_w = (size_t)(((BridgeWide)ib * wave) / zi);
        size_t go_w = io ? (size_t)(((BridgeWide)io * wave) / zi) : 0;
        size_t gs_w = is ? (size_t)(((BridgeWide)is * wave) / zi) : 0;
        if (!fb_w) fb_w = 1;
        if (ko && !fo_w) fo_w = 1;
        if (ks && !fs_w) fs_w = 1;
        if (!gb_w) gb_w = 1;
        if (io && !go_w) go_w = 1;
        if (is && !gs_w) gs_w = 1;
        count_of(&fb->lower, fb_w + gb_w);
        count_of(&fb->upper, fo_w + go_w);
        count_of(&fb->str_w, fs_w + gs_w);
        fb->carry_valid = false;
    } else {
        count_of(&fb->lower, wave), count_of(&fb->upper, ko), count_of(&fb->str_w, ks);
    }
    fb->open = true;
}

static bool free_text_port(const Simplex *s, size_t i, size_t base_w) {
    if (base_w <= 1) return false;
    size_t x = s->port_sym[i];
    if (x - s->band_first < s->banded) return false;
    if (s->forbid && x < s->n_forbid) {
        size_t one = (size_t)1 << (SPAN_PLACES >> 1 >> 1);
        if (s->forbid[x] < one) return false;
    }
    return true;
}

static bool build_channel(const Holarchy *h, FaceBridge *fb, const Simplex *s, size_t prefix,
                          bool is_str, size_t budget, size_t marks, size_t *out) {
    size_t octets = (size_t)1 << CHAR_BIT;
    BridgeSlot *here = node_slot(fb, prefix, false);
    BridgeWide h_through = here ? (is_str ? here->c : here->a) : 0;
    if (!h_through) {
        memcpy(out, fb->last_base, s->n_ports * sizeof *out);
        return false;
    }
    BridgeWide *br = is_str ? fb->branch_str : fb->branch;
    memset(br, 0, octets * sizeof *br);
    const Runs *runs = &h->lv[0].runs;
    BridgeWide end = prefix ? (is_str ? here->d : here->b) : 0, sum = 0;
    for (size_t i = 0; i < s->n_ports; i++) if (free_text_port(s, i, fb->last_base[i])) {
        size_t x = s->port_sym[i];
        if (x >= octets) continue;
        size_t ch = runs_find(runs, prefix, x);
        if (ch != NONE) {
            BridgeSlot *ca = node_slot(fb, ch, false);
            BridgeWide cv = ca ? (is_str ? ca->c : ca->a) : 0;
            if (cv) br[x] += cv, sum += cv;
        }
    }
    if (!marks) end = 0;
    size_t scale = marks ? marks : 1;
    BridgeWide total = sum * scale + end * marks;
    if (!total) {
        memcpy(out, fb->last_base, s->n_ports * sizeof *out);
        return false;
    }
    BridgeWide phase = 0;
    for (size_t i = 0; i < s->n_ports; i++) {
        out[i] = fb->last_base[i];
        if (!free_text_port(s, i, fb->last_base[i])) continue;
        size_t x = s->port_sym[i];
        if (x >= octets) continue;
        BridgeWide weight = br[x] * scale;
        if (end && cut_of(h, x) == CUT_SEP) weight += end * (fb->last_base[i] - 1);
        BridgeWide debt = weight * budget + phase;
        out[i] = 1 + (size_t)(debt / total);
        phase = debt % total;
    }
    if (phase) refuse("fractional phase in bridge_apply");
    return true;
}

static void pool_three(FaceBridge *fb, size_t n, size_t wave,
                       const Count *wb, const Count *wo, const Count *ws,
                       bool has_o, bool has_s,
                       const size_t *pb, const size_t *po, const size_t *ps, size_t *out) {
    if (has_o && has_s) {
        split_open(&fb->split, wo, ws, wave);
        split_pool(&fb->split, n, ps, po, fb->last_tmp);
        count_add(&fb->tmp_sum, wo, ws);
        split_open(&fb->split, &fb->tmp_sum, wb, wave);
        split_pool(&fb->split, n, pb, fb->last_tmp, out);
    } else if (has_o) {
        split_open(&fb->split, wo, wb, wave);
        split_pool(&fb->split, n, pb, po, out);
    } else if (has_s) {
        split_open(&fb->split, ws, wb, wave);
        split_pool(&fb->split, n, pb, ps, out);
    } else {
        memcpy(out, pb, n * sizeof *out);
    }
}

void bridge_apply(void *self, const Simplex *s, size_t *drive) {
    Holarchy *h = self;
    FaceBridge *fb = &h->bridge;
    fb->blended = false;
    if (!fb->open || !s->n_ports) return;

    size_t at = h->lv[0].places[h->here].at;
    size_t sep_u = sep_unit_at(h, at);
    size_t prefix = (!at || sep_u != NONE) ? 0 : at;
    BridgeSlot *here = node_slot(fb, prefix, false);
    if (!here || (!here->a && !here->c)) return;

    size_t octets = (size_t)1 << CHAR_BIT;
    if (fb->branch_cap < octets) {
        fb->branch = room_for(fb->branch, &fb->branch_cap, octets, sizeof *fb->branch);
        fb->branch_str = resized(fb->branch_str, fb->branch_cap, sizeof *fb->branch_str);
    }

    size_t budget = 0, marks = 0;
    for (size_t i = 0; i < s->n_ports; i++) if (free_text_port(s, i, drive[i])) {
        size_t x = s->port_sym[i];
        if (x >= octets) continue;
        budget += drive[i] - 1;
        if (cut_of(h, x) == CUT_SEP) marks += drive[i] - 1;
    }
    if (!budget) return;

    if (s->n_ports > fb->last_cap) {
        fb->last_base = room_for(fb->last_base, &fb->last_cap, s->n_ports, sizeof *fb->last_base);
        fb->last_guided = resized(fb->last_guided, fb->last_cap, sizeof *fb->last_guided);
        fb->last_str = resized(fb->last_str, fb->last_cap, sizeof *fb->last_str);
        fb->last_tmp = resized(fb->last_tmp, fb->last_cap, sizeof *fb->last_tmp);
    }
    fb->last_n = s->n_ports;
    memcpy(fb->last_base, drive, s->n_ports * sizeof *drive);

    bool ok_o = fb->has_ord && build_channel(h, fb, s, prefix, false, budget, marks, fb->last_guided);
    bool ok_s = fb->has_str && build_channel(h, fb, s, prefix, true, budget, marks, fb->last_str);
    if (!ok_o && !ok_s) return;
    if (!ok_o) memcpy(fb->last_guided, fb->last_base, s->n_ports * sizeof *drive);
    if (!ok_s) memcpy(fb->last_str, fb->last_base, s->n_ports * sizeof *drive);
    if (s->stage_traced) {
        s->stage_traced(s->stage_trace_self, s, SIMPLEX_STAGE_BRIDGE_ORD, fb->last_guided);
        s->stage_traced(s->stage_trace_self, s, SIMPLEX_STAGE_BRIDGE_STR, fb->last_str);
    }

    /* Exact orthogonal Flock consensus with L1_LENT (GenerativeFlock.lean, Stage 24.1):
     * L1_LENT (inside lower) and BRIDGE_STR are 9.5:1 redundant prompt-local repetition observers,
     * while BRIDGE_ORD supplies independent corpus-wide diversity. Lift lower precision by (W + H_lent)/W
     * (never starving BRIDGE_ORD) and discount ONLY redundant BRIDGE_STR by residual (W - H_lent)/W. */
    size_t lent_held = 0;
    if (s->unified) {
        size_t lim = s->n_lent < SIMPLEX_TOLD ? s->n_lent : SIMPLEX_TOLD;
        for (size_t j = 0; j < lim; j++) {
            const Lent *l = &s->lent[j];
            if (!l->claims && !l->escape && l->held) lent_held += l->held;
        }
    }
    if (lent_held && s->wave) {
        Count wb = {0}, ws = {0}, num = {0}, den = {0}, rem = {0};
        count_of(&den, s->wave);
        scale_count(&num, &fb->lower, s->wave + lent_held, &fb->split.tmp);
        count_divide(&wb, &rem, &num, &den);
        if (!wb.n) count_of(&wb, 1);
        const Count *str_use = &fb->str_w;
        if (fb->has_str) {
            size_t rem_w = s->wave > lent_held ? s->wave - lent_held : 1;
            scale_count(&num, &fb->str_w, rem_w, &fb->split.tmp);
            count_divide(&ws, &rem, &num, &den);
            if (!ws.n) count_of(&ws, 1);
            str_use = &ws;
        }
        pool_three(fb, s->n_ports, s->wave, &wb, &fb->upper, str_use,
                   fb->has_ord, fb->has_str, fb->last_base, fb->last_guided, fb->last_str, drive);
        count_free(&wb), count_free(&ws), count_free(&num), count_free(&den), count_free(&rem);
    } else {
        pool_three(fb, s->n_ports, s->wave, &fb->lower, &fb->upper, &fb->str_w,
                   fb->has_ord, fb->has_str, fb->last_base, fb->last_guided, fb->last_str, drive);
    }
    fb->blended = true;
}

static size_t count_share(BridgeSplit *p, const Count *num, const Count *den, size_t wave) {
    if (!num->n || !den->n) return 0;
    scale_count(&p->a, num, wave, &p->tmp);
    count_divide(&p->b, &p->residue, &p->a, den);
    if (p->b.n > 1) return wave;
    size_t v = p->b.n ? p->b.limb[0] : 0;
    return v > wave ? wave : v;
}

void bridge_follow(Holarchy *h, size_t said) {
    FaceBridge *fb = &h->bridge;
    if (!fb->open) return;
    if (!fb->blended) {
        fb->open = false;
        return;
    }
    const Simplex *m = &h->lv[0].m;
    size_t p = said < m->port_of_len ? m->port_of[said] : NONE;
    if (p == NONE || p >= fb->last_n || !fb->last_base[p]) {
        fb->open = false, fb->carry_valid = false;
        return;
    }
    if (fb->has_ord && !fb->last_guided[p]) { fb->open = false, fb->carry_valid = false; return; }
    if (fb->has_str && !fb->last_str[p]) { fb->open = false, fb->carry_valid = false; return; }
    scale_count(&fb->lower, &fb->lower, fb->last_base[p], &fb->split.tmp);
    if (fb->has_ord) scale_count(&fb->upper, &fb->upper, fb->last_guided[p], &fb->split.tmp);
    if (fb->has_str) scale_count(&fb->str_w, &fb->str_w, fb->last_str[p], &fb->split.tmp);
    if (cut_of(h, said) == CUT_WORD) {
        fb->saw_word = true;
    } else {
        if (fb->saw_word && h->n > 1) {
            size_t wave = h->lv[1].m.wave;
            count_add(&fb->tmp_sum, &fb->lower, &fb->upper);
            if (fb->has_str) {
                Count tot = {0};
                count_add(&tot, &fb->tmp_sum, &fb->str_w);
                fb->carry_base = count_share(&fb->split, &fb->lower, &tot, wave);
                fb->carry_ord = fb->has_ord ? count_share(&fb->split, &fb->upper, &tot, wave) : fb->carry_base;
                fb->carry_str = count_share(&fb->split, &fb->str_w, &tot, wave);
                count_free(&tot);
            } else {
                fb->carry_base = count_share(&fb->split, &fb->lower, &fb->tmp_sum, wave);
                fb->carry_ord = fb->has_ord ? count_share(&fb->split, &fb->upper, &fb->tmp_sum, wave) : fb->carry_base;
                fb->carry_str = fb->carry_base;
            }
            fb->carry_valid = true;
        }
        fb->open = false;
    }
}
