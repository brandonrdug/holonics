/* bridge.c: zero-mutation age-0 Level-1 -> Level-0 PathWitness bridge.
 * Reads Level 1's active faces virtually across a pending separator via
 * simplex_visit_after(), applies the Locale unit Bayes factor once per
 * whole unit at the word boundary (Age0DoobTelescope.lean), and pools
 * Level 0 and Level 1 drives by exact two-remainder crossing before
 * depart(), settle_entry(), and guard_closed() run in resolve(). */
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
            e->key = node, e->stamp = fb->gen, e->a = 0, e->b = 0;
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
            e->key = u, e->stamp = fb->gen, e->a = 0, e->b = 0;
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

void bridge_reset(FaceBridge *fb) {
    fb->gen++;
    if (!fb->gen) {
        if (fb->node_tab) memset(fb->node_tab, 0, fb->node_cap * sizeof *fb->node_tab);
        if (fb->unit_tab) memset(fb->unit_tab, 0, fb->unit_cap * sizeof *fb->unit_tab);
        fb->gen = 1;
    }
    fb->node_used = fb->unit_used = 0;
    fb->admitted = fb->weighted_mass = 0;
    fb->open = fb->blended = false;
    fb->last_n = 0;
}

void bridge_free(FaceBridge *fb) {
    free(fb->node_tab), free(fb->unit_tab), free(fb->unit_list);
    free(fb->branch), free(fb->last_base), free(fb->last_guided);
    count_free(&fb->upper), count_free(&fb->lower);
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
        if (s->lent[j].claims && s->lent[j].len) return true;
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
                                BridgeWide *cls_cache, bool *have_cache) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    const Locale *r = h->hold.past.locale;
    const Crossing *c = &h->crossing;
    if (!r || !c->deficit || !c->earned || !fb->root_paid) return one;
    if (u >= r->units.n || !r->units.total[u]) return unit_pair_veto_scale(h, r, c, u, cls_cache, have_cache);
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
    ue->a += cells;
    ue->b = at;
}

static BridgeWide finalize_units(const Holarchy *h, FaceBridge *fb) {
    const Level *l = &h->lv[0];
    size_t one = (size_t)1 << HOLD_FRACTION;
    BridgeWide m2 = 0, cls_cache[(size_t)1 << CHAR_BIT];
    bool have_cache[(size_t)1 << CHAR_BIT] = {0};
    for (size_t idx = 0; idx < fb->unit_used; idx++) {
        size_t u = fb->unit_list[idx];
        BridgeSlot *ue = unit_find(fb, u);
        size_t at = (size_t)ue->b, scale = unit_locale_scale(h, fb, u, cls_cache, have_cache);
        BridgeWide f = ue->a, w = (f * scale) / one;
        if (!w) w = 1;
        fb->weighted_mass += w, m2 += w * scale;
        node_slot(fb, at, true)->b += w;
        for (size_t x = at; x; x = l->runs.node[x].parent) node_slot(fb, x, true)->a += w;
        node_slot(fb, 0, true)->a += w;
    }
    if (!m2) return 0;
    BridgeWide eff = (fb->weighted_mass * fb->weighted_mass * one) / m2;
    return eff > fb->admitted ? fb->admitted : eff;
}

void bridge_prepare(Holarchy *h) {
    FaceBridge *fb = &h->bridge;
    Simplex *m = &h->lv[0].m;
    fb->blended = false;
    if (!h->voiced || h->n <= 1 || !h->n_cut0 || !m->resolved || m->plain || m->laid.card || h->lv[1].m.laid.card) {
        fb->open = false;
        return;
    }
    if (knower_owns(h, m)) {
        fb->open = false;
        return;
    }
    size_t at = h->lv[0].places[h->here].at;
    size_t sep_u = sep_unit_at(h, at);
    if (at && sep_u == NONE) return;

    bridge_reset(fb);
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
    BridgeWide eff = fb->unit_used ? finalize_units(h, fb) : 0;
    if (eff) {
        size_t K = eff > up->wave ? up->wave : (size_t)eff;
        count_of(&fb->upper, K), count_of(&fb->lower, up->wave), fb->open = true;
    }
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

void bridge_apply(void *self, const Simplex *s, size_t *drive) {
    Holarchy *h = self;
    FaceBridge *fb = &h->bridge;
    fb->blended = false;
    if (!fb->open || !s->n_ports) return;

    size_t at = h->lv[0].places[h->here].at;
    size_t sep_u = sep_unit_at(h, at);
    size_t prefix = (!at || sep_u != NONE) ? 0 : at;
    BridgeSlot *here = node_slot(fb, prefix, false);
    if (!here || !here->a) return;

    size_t octets = (size_t)1 << CHAR_BIT;
    fb->branch = room_for(fb->branch, &fb->branch_cap, octets, sizeof *fb->branch);
    memset(fb->branch, 0, octets * sizeof *fb->branch);

    const Runs *runs = &h->lv[0].runs;
    BridgeWide end = prefix ? here->b : 0, sum = 0;
    size_t budget = 0, marks = 0;
    for (size_t i = 0; i < s->n_ports; i++) if (free_text_port(s, i, drive[i])) {
        size_t x = s->port_sym[i];
        if (x >= octets) continue;
        budget += drive[i] - 1;
        if (cut_of(h, x) == CUT_SEP) marks += drive[i] - 1;
    }
    if (!budget) return;
    for (size_t i = 0; i < s->n_ports; i++) if (free_text_port(s, i, drive[i])) {
        size_t x = s->port_sym[i];
        if (x >= octets) continue;
        size_t ch = runs_find(runs, prefix, x);
        if (ch != NONE) {
            BridgeSlot *ca = node_slot(fb, ch, false);
            if (ca && ca->a) fb->branch[x] += ca->a, sum += ca->a;
        }
    }
    if (!marks) end = 0;
    size_t scale = marks ? marks : 1;
    BridgeWide total = sum * scale + end * marks;
    if (!total) return;

    if (s->n_ports > fb->last_cap) {
        fb->last_base = room_for(fb->last_base, &fb->last_cap, s->n_ports, sizeof *fb->last_base);
        fb->last_guided = resized(fb->last_guided, fb->last_cap, sizeof *fb->last_guided);
    }
    fb->last_n = s->n_ports;
    memcpy(fb->last_base, drive, s->n_ports * sizeof *drive);

    BridgeWide phase = 0;
    for (size_t i = 0; i < s->n_ports; i++) {
        fb->last_guided[i] = fb->last_base[i];
        if (!free_text_port(s, i, fb->last_base[i])) continue;
        size_t x = s->port_sym[i];
        if (x >= octets) continue;
        BridgeWide weight = fb->branch[x] * scale;
        if (end && cut_of(h, x) == CUT_SEP) weight += end * (fb->last_base[i] - 1);
        BridgeWide debt = weight * budget + phase;
        fb->last_guided[i] = 1 + (size_t)(debt / total);
        phase = debt % total;
    }
    if (phase) refuse("fractional phase in bridge_apply");

    split_open(&fb->split, &fb->upper, &fb->lower, s->wave);
    split_pool(&fb->split, s->n_ports, fb->last_base, fb->last_guided, drive);
    fb->blended = true;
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
    if (p == NONE || p >= fb->last_n || !fb->last_base[p] || !fb->last_guided[p]) {
        fb->open = false;
        return;
    }
    scale_count(&fb->upper, &fb->upper, fb->last_guided[p], &fb->split.tmp);
    scale_count(&fb->lower, &fb->lower, fb->last_base[p], &fb->split.tmp);
    if (cut_of(h, said) != CUT_WORD) fb->open = false;
}
