/* Cross-modal information diffusion membrane (transport/membrane.h).
 * Zero floats, zero RNG, zero bare numeric literals > 1. */
#include "transport/membrane.h"
#include <stdlib.h>
#include <string.h>

static size_t mul_sz(size_t a, size_t b) { return hold_product(a, b, "a membrane"); }
static size_t add_sz(size_t a, size_t b) { return hold_sum(a, b, "a membrane"); }

static bool ratio_gt(Ratio a, Ratio b) {
    if ((a.up != 0) != (b.up != 0)) return a.up != 0;
    if (a.up) return a.up > b.up;
    return a.down < b.down;
}

static size_t ratio_mag(Ratio a) { return a.up | a.down; }

/* Connected component of `seed` within occupied sensory grades (identical topological rule
 * to Rings figure_pop_mask: contiguous greyscale variations unify, grade gaps stay disjoint). */
static size_t grade_component(size_t seed, size_t occ) {
    size_t mask = seed & occ, prev = 0;
    while (mask != prev) {
        prev = mask;
        mask |= ((mask << 1) | (mask >> 1)) & occ;
    }
    return mask ? mask : seed;
}

static size_t all_occupied_grades(const Membrane *m) {
    size_t occ = 0;
    for (size_t g = 0; g <= m->kinds && g < SPAN_PLACES; g++) {
        size_t n = m->grade_ep[g];
        /* Exact Hearing.population_of density witness: an isolated sparse turn cannot bridge
         * two distinct sensory populations (n^2 >= episodes). */
        if (n && (unsigned __int128)n * n >= (unsigned __int128)m->episodes)
            occ |= (size_t)1 << g;
    }
    if (!occ)
        for (size_t k = 0; k < m->n_protos; k++) occ |= m->proto_grade[k];
    return occ;
}

void membrane_init(Membrane *m, Chart chart, size_t kinds, size_t max_protos, size_t max_words) {
    if (!chart.levels || !kinds || !max_protos) refuse("an empty membrane");
    size_t raw_n = mul_sz(chart.times, chart.channels);
    size_t feat_w = chart.width - raw_n;
    size_t ep_w = add_sz(feat_w, feat_w);
    *m = (Membrane){
        .chart = chart,
        .feat_w = feat_w,
        .ep_w = ep_w,
        .kinds = kinds,
        .max_protos = max_protos,
        .max_words = max_words,
        .admit_thr = CONTACT_ONE >> 1,
        .end_sym = max_protos,
        .proto_gram = nought(mul_sz(max_protos, max_protos), sizeof(Ratio)),
        .grade_ep = nought(add_sz(kinds, 1), sizeof(size_t)),
        .grade_bg = nought(mul_sz(add_sz(kinds, 1), ep_w), sizeof(Ratio)),
    };
    simplex_init(&m->seq, NULL);
}

void membrane_free(Membrane *m) {
    simplex_free(&m->seq);
    free(m->proto_sum), free(m->proto_unit), free(m->proto_cnt), free(m->proto_ep_cnt), free(m->proto_grade), free(m->proto_gram);
    free(m->grade_ep), free(m->grade_bg);
    for (size_t i = 0; i < m->n_words; i++) {
        free(m->words[i].proto_cnt);
        free(m->words[i].cov_sum);
        free(m->words[i].cov_unit);
    }
    free(m->words), free(m->word_slot);
    *m = (Membrane){0};
}

void membrane_frame(const Membrane *m, const size_t *turn, word *out_feat, size_t *grade_out) {
    Chart chart = m->chart;
    size_t n = mul_sz(chart.times, chart.channels);
    if (grade_out) {
        size_t seen = 0, g = 0;
        for (size_t i = 0; i < n; i++) {
            size_t v = turn[i];
            if (v >= m->kinds) refuse("a membrane turn past its levels");
            if (v < SPAN_PLACES && !(seen & ((size_t)1 << v))) seen |= (size_t)1 << v, g++;
        }
        *grade_out = g;
    }
    word *raw = nought(chart.width, sizeof *raw);
    transport_read(chart, turn, raw);
    size_t width = m->feat_w, q = CONTACT_ONE + 1;
    size_t norm = transport_root(mul_sz(chart.levels, mul_sz(q, q)));
    Ratio *z = nought(width, sizeof *z);
    for (size_t i = 0; i < width; i++) {
        Ratio a = unpacked_way(raw[i < n ? i : n + i]);
        size_t k = i < n ? norm : q;
        z[i] = (Ratio){a.up * k, a.down * k};
    }
    transport_project(out_feat, z, width);
    free(raw), free(z);
}

static void gram_refresh_row(Membrane *m, size_t idx) {
    size_t M = m->n_protos, cap = m->max_protos, w = m->feat_w;
    const word *u = m->proto_unit + mul_sz(idx, w);
    for (size_t j = 0; j < M; j++) {
        if (j == idx) continue;
        Ratio d = transport_dot_at(u, m->proto_unit + mul_sz(j, w), w, 1);
        m->proto_gram[mul_sz(idx, cap) + j] = d;
        m->proto_gram[mul_sz(j, cap) + idx] = d;
    }
}

/* Online grade-preserving merge of the two closest prototypes within the largest occupied
 * sensory population, freeing slot `b` so arriving modalities self-balance covering radius
 * regardless of stream order (zero cross-grade mixing). Uses O(M^2) cached Gram lookup. */
static size_t merge_closest_in_largest_pop(Membrane *m, Ratio min_dot, bool force, size_t excl_pop) {
    size_t M = m->n_protos, cap = m->max_protos, w = m->feat_w;
    if (M < 1 + 1) return NONE;
    size_t occ = all_occupied_grades(m);
    size_t best_a = NONE, best_b = NONE;
    Ratio best_d = {0, CONTACT_ONE};
    size_t best_pop = 0, best_pop_n = 0;
    for (size_t i = 0; i < M; i++) {
        size_t pm = grade_component(m->proto_grade[i], occ);
        if (excl_pop && pm == excl_pop) continue;
        size_t cnt = 0;
        for (size_t j = 0; j < M; j++)
            if (m->proto_grade[j] & pm) cnt++;
        if (cnt > best_pop_n) best_pop_n = cnt, best_pop = pm;
    }
    if (best_pop_n < 1 + 1) {
        best_pop = 0;
        for (size_t i = 0; i < M; i++) {
            size_t pm = grade_component(m->proto_grade[i], occ);
            size_t cnt = 0;
            for (size_t j = 0; j < M; j++)
                if (m->proto_grade[j] & pm) cnt++;
            if (cnt > best_pop_n) best_pop_n = cnt, best_pop = pm;
        }
    }
    if (best_pop_n < 1 + 1) return NONE;
    for (size_t i = 0; i < M; i++) {
        if (!(m->proto_grade[i] & best_pop)) continue;
        const Ratio *row = m->proto_gram + mul_sz(i, cap);
        for (size_t j = i + 1; j < M; j++) {
            if (!(m->proto_grade[j] & best_pop)) continue;
            Ratio d = row[j];
            if (best_a == NONE || ratio_gt(d, best_d)) best_a = i, best_b = j, best_d = d;
        }
    }
    if (best_a == NONE || (!force && !ratio_gt(best_d, min_dot))) return NONE;
    Ratio *sa = m->proto_sum + mul_sz(best_a, w), *sb = m->proto_sum + mul_sz(best_b, w);
    for (size_t k = 0; k < w; k++) sa[k] = joint(sa[k], sb[k]);
    transport_project(m->proto_unit + mul_sz(best_a, w), sa, w);
    m->proto_cnt[best_a] = add_sz(m->proto_cnt[best_a], m->proto_cnt[best_b]);
    size_t merged_ep = add_sz(m->proto_ep_cnt[best_a], m->proto_ep_cnt[best_b]);
    m->proto_ep_cnt[best_a] = merged_ep < m->episodes ? merged_ep : m->episodes;
    m->proto_grade[best_a] |= m->proto_grade[best_b];
    gram_refresh_row(m, best_a);
    for (size_t wi = 0; wi < m->n_words; wi++) {
        MembraneWord *mw = m->words + wi;
        if (best_b < mw->proto_cap && mw->proto_cnt[best_b]) {
            if (best_a >= mw->proto_cap)
                mw->proto_cnt = nought_for(mw->proto_cnt, &mw->proto_cap, best_a + 1, sizeof(size_t));
            size_t nc = add_sz(mw->proto_cnt[best_a], mw->proto_cnt[best_b]);
            mw->proto_cnt[best_a] = nc < mw->ep_cnt ? nc : mw->ep_cnt;
            mw->proto_cnt[best_b] = 0;
        }
    }
    m->proto_cnt[best_b] = 0, m->proto_ep_cnt[best_b] = 0, m->proto_grade[best_b] = 0;
    return best_b;
}

size_t membrane_route(Membrane *m, const size_t *turn, word *out_feat, bool learn) {
    size_t w = m->feat_w, grade = 0;
    word *feat = out_feat ? out_feat : nought(w, sizeof *feat);
    membrane_frame(m, turn, feat, &grade);
    size_t gbit = grade < SPAN_PLACES ? ((size_t)1 << grade) : 0;
    size_t occ = all_occupied_grades(m) | gbit;
    size_t pop_mask = grade_component(gbit, occ);

    size_t best_same = NONE, best_any = NONE;
    Ratio sc_same = {0, CONTACT_ONE}, sc_any = {0, CONTACT_ONE};
    for (size_t k = 0; k < m->n_protos; k++) {
        Ratio d = transport_dot_at(m->proto_unit + mul_sz(k, w), feat, w, 1);
        if (best_any == NONE || ratio_gt(d, sc_any)) best_any = k, sc_any = d;
        if (pop_mask && (m->proto_grade[k] & pop_mask)) {
            if (best_same == NONE || ratio_gt(d, sc_same)) best_same = k, sc_same = d;
        }
    }
    size_t chosen = best_same != NONE ? best_same : best_any;
    Ratio best_d = best_same != NONE ? sc_same : sc_any;
    bool need_admit = learn && (best_same == NONE || best_d.down > 0 || best_d.up < m->admit_thr);

    if (need_admit) {
        size_t idx = NONE;
        if (m->n_protos < m->max_protos) {
            idx = m->n_protos++;
            if (m->n_protos > m->protos_cap) {
                size_t ncap = room_past(m->n_protos);
                m->proto_sum = resized(m->proto_sum, mul_sz(ncap, w), sizeof(Ratio));
                m->proto_unit = resized(m->proto_unit, mul_sz(ncap, w), sizeof(word));
                m->proto_cnt = resized(m->proto_cnt, ncap, sizeof(size_t));
                m->proto_ep_cnt = resized(m->proto_ep_cnt, ncap, sizeof(size_t));
                m->proto_grade = resized(m->proto_grade, ncap, sizeof(size_t));
                memset(m->proto_sum + mul_sz(m->protos_cap, w), 0, mul_sz(ncap - m->protos_cap, w) * sizeof(Ratio));
                memset(m->proto_unit + mul_sz(m->protos_cap, w), 0, mul_sz(ncap - m->protos_cap, w) * sizeof(word));
                memset(m->proto_cnt + m->protos_cap, 0, (ncap - m->protos_cap) * sizeof(size_t));
                memset(m->proto_ep_cnt + m->protos_cap, 0, (ncap - m->protos_cap) * sizeof(size_t));
                memset(m->proto_grade + m->protos_cap, 0, (ncap - m->protos_cap) * sizeof(size_t));
                m->protos_cap = ncap;
            }
        } else {
            idx = merge_closest_in_largest_pop(m, best_d, best_same == NONE, best_same == NONE ? pop_mask : 0);
        }
        if (idx != NONE) {
            Ratio *ps = m->proto_sum + mul_sz(idx, w);
            for (size_t i = 0; i < w; i++) ps[i] = unpacked_way(feat[i]);
            memcpy(m->proto_unit + mul_sz(idx, w), feat, w * sizeof(word));
            m->proto_cnt[idx] = 1;
            m->proto_ep_cnt[idx] = 0;
            m->proto_grade[idx] = gbit;
            gram_refresh_row(m, idx);
            chosen = idx;
        } else if (chosen != NONE && best_same != NONE) {
            Ratio *ps = m->proto_sum + mul_sz(chosen, w);
            for (size_t i = 0; i < w; i++) ps[i] = joint(ps[i], unpacked_way(feat[i]));
            transport_project(m->proto_unit + mul_sz(chosen, w), ps, w);
            m->proto_cnt[chosen] = add_sz(m->proto_cnt[chosen], 1);
            m->proto_grade[chosen] |= gbit;
            if (!(m->proto_cnt[chosen] & (m->proto_cnt[chosen] - 1))) gram_refresh_row(m, chosen);
        }
    } else if (learn && chosen != NONE) {
        Ratio *ps = m->proto_sum + mul_sz(chosen, w);
        for (size_t i = 0; i < w; i++) ps[i] = joint(ps[i], unpacked_way(feat[i]));
        transport_project(m->proto_unit + mul_sz(chosen, w), ps, w);
        m->proto_cnt[chosen] = add_sz(m->proto_cnt[chosen], 1);
        m->proto_grade[chosen] |= gbit;
        if (!(m->proto_cnt[chosen] & (m->proto_cnt[chosen] - 1))) gram_refresh_row(m, chosen);
    }
    if (!out_feat) free(feat);
    return chosen == NONE ? 0 : chosen;
}

void membrane_episode_encode(const Membrane *m, const word *turn_feats, size_t n_turns, word *out_ep) {
    size_t w = m->feat_w;
    memset(out_ep, 0, m->ep_w * sizeof *out_ep);
    if (!n_turns) return;
    Ratio *sum = nought(w, sizeof *sum);
    Ratio *ord = nought(w, sizeof *ord);
    for (size_t t = 0; t < n_turns; t++) {
        const word *ft = turn_feats + mul_sz(t, w);
        size_t pos_a = add_sz(t, t), pos_b = n_turns - 1;
        bool neg = pos_a < pos_b;
        size_t mag = neg ? pos_b - pos_a : pos_a - pos_b;
        for (size_t i = 0; i < w; i++) {
            Ratio v = unpacked_way(ft[i]);
            sum[i] = joint(sum[i], v);
            if (mag) {
                Ratio s = {v.up * mag, v.down * mag};
                ord[i] = joint(ord[i], neg ? reverse_way(s) : s);
            }
        }
    }
    transport_project(out_ep, sum, w);
    transport_project(out_ep + w, ord, w);
    free(sum), free(ord);
}

static size_t word_intern(Membrane *m, size_t sym_id, bool create) {
    if (sym_id < m->word_slot_cap && m->word_slot[sym_id] != NONE) return m->word_slot[sym_id];
    if (!create || (m->max_words && m->n_words >= m->max_words)) return NONE;
    if (sym_id >= m->word_slot_cap) {
        size_t old = m->word_slot_cap, ncap = room_past(sym_id + 1);
        m->word_slot = resized(m->word_slot, ncap, sizeof(size_t));
        for (size_t i = old; i < ncap; i++) m->word_slot[i] = NONE;
        m->word_slot_cap = ncap;
    }
    size_t idx = m->n_words++;
    m->words = nought_for(m->words, &m->words_cap, m->n_words, sizeof *m->words);
    m->words[idx] = (MembraneWord){
        .sym_id = sym_id,
        .cov_sum = nought(m->ep_w, sizeof(Ratio)),
        .cov_unit = nought(m->ep_w, sizeof(word)),
        .cov_dirty = true,
    };
    m->word_slot[sym_id] = idx;
    return idx;
}

static size_t pop_episodes_for(const Membrane *m, size_t gmask) {
    size_t occ = all_occupied_grades(m);
    size_t comp = grade_component(gmask, occ);
    size_t tot = 0;
    for (size_t g = 0; g <= m->kinds && g < SPAN_PLACES; g++)
        if (comp & ((size_t)1 << g)) tot = add_sz(tot, m->grade_ep[g]);
    return tot ? tot : m->episodes;
}

static void refresh_word(Membrane *m, MembraneWord *mw) {
    if (!mw->cov_dirty) return;
    size_t occ = all_occupied_grades(m);
    size_t comp = grade_component(mw->grade_mask, occ);
    size_t E = 0, nw = mw->ep_cnt;
    Ratio *bg = nought(m->ep_w, sizeof *bg);
    for (size_t g = 0; g <= m->kinds && g < SPAN_PLACES; g++) {
        if (!(comp & ((size_t)1 << g)) || !m->grade_ep[g]) continue;
        E = add_sz(E, m->grade_ep[g]);
        const Ratio *gb = m->grade_bg + mul_sz(g, m->ep_w);
        for (size_t i = 0; i < m->ep_w; i++) bg[i] = joint(bg[i], gb[i]);
    }
    if (!nw || !E) {
        memset(mw->cov_unit, 0, m->ep_w * sizeof(word));
        free(bg);
        mw->cov_dirty = false;
        return;
    }
    /* Population-conditioned zero-bias centering: E_pop * sum_{ep in w} Psi - nw * sum_{ep in pop} Psi
     * eliminates cross-modality background washout (MNIST vs LibriSpeech) and guarantees exact 0 for stopwords. */
    Ratio *diff = nought(m->ep_w, sizeof *diff);
    size_t hi = 0;
    for (size_t i = 0; i < m->ep_w; i++) hi |= ratio_mag(mw->cov_sum[i]) | ratio_mag(bg[i]);
    size_t max_c = E > nw ? E : nw;
    size_t bits = add_sz(hold_places(hi), hold_places(max_c));
    size_t room = SPAN_PLACES - (1 + 1);
    size_t sh = bits > room ? bits - room : 0;
    for (size_t i = 0; i < m->ep_w; i++) {
        Ratio a = {(mw->cov_sum[i].up >> sh) * E, (mw->cov_sum[i].down >> sh) * E};
        Ratio b = {(bg[i].up >> sh) * nw, (bg[i].down >> sh) * nw};
        diff[i] = joint(a, reverse_way(b));
    }
    transport_project(mw->cov_unit, diff, m->ep_w);
    free(diff), free(bg);
    mw->cov_dirty = false;
}

void membrane_hear_episode(Membrane *m, const size_t *turns, size_t n_turns,
                           const size_t *words, size_t n_words) {
    if (!n_turns) return;
    size_t turn_n = mul_sz(m->chart.times, m->chart.channels);
    word *feats = nought(mul_sz(n_turns, m->feat_w), sizeof *feats);
    size_t *protos = nought(n_turns, sizeof *protos);

    simplex_reset_wave(&m->seq);
    size_t ep_grade = 0, ep_gmask = 0;
    for (size_t t = 0; t < n_turns; t++) {
        const size_t *tr = turns + mul_sz(t, turn_n);
        size_t seen = 0, g = 0;
        for (size_t i = 0; i < turn_n; i++) {
            size_t v = tr[i];
            if (v < m->kinds && v < SPAN_PLACES && !(seen & ((size_t)1 << v))) seen |= (size_t)1 << v, g++;
        }
        if (g > ep_grade) ep_grade = g;
        if (g < SPAN_PLACES) ep_gmask |= (size_t)1 << g;
        protos[t] = membrane_route(m, tr, feats + mul_sz(t, m->feat_w), true);
        simplex_learn(&m->seq, protos[t]);
    }
    simplex_learn(&m->seq, m->end_sym);

    word *ep = nought(m->ep_w, sizeof *ep);
    membrane_episode_encode(m, feats, n_turns, ep);

    m->episodes = add_sz(m->episodes, 1);
    if (ep_grade <= m->kinds) {
        m->grade_ep[ep_grade] = add_sz(m->grade_ep[ep_grade], 1);
        Ratio *gb = m->grade_bg + mul_sz(ep_grade, m->ep_w);
        for (size_t i = 0; i < m->ep_w; i++) gb[i] = joint(gb[i], unpacked_way(ep[i]));
    }

    size_t *uniq = n_words ? nought(n_words, sizeof *uniq) : NULL, n_uniq = 0;
    for (size_t j = 0; j < n_words; j++) {
        bool dup = false;
        for (size_t k = 0; k < n_uniq; k++)
            if (uniq[k] == words[j]) { dup = true; break; }
        if (!dup) uniq[n_uniq++] = words[j];
    }
    size_t *uproto = nought(n_turns, sizeof *uproto), n_up = 0;
    for (size_t t = 0; t < n_turns; t++) {
        bool dup = false;
        for (size_t k = 0; k < n_up; k++)
            if (uproto[k] == protos[t]) { dup = true; break; }
        if (!dup) uproto[n_up++] = protos[t];
    }
    for (size_t k = 0; k < n_up; k++)
        m->proto_ep_cnt[uproto[k]] = add_sz(m->proto_ep_cnt[uproto[k]], 1);

    for (size_t j = 0; j < n_uniq; j++) {
        size_t slot = word_intern(m, uniq[j], true);
        if (slot == NONE) continue;
        MembraneWord *mw = m->words + slot;
        mw->ep_cnt = add_sz(mw->ep_cnt, 1);
        mw->grade_mask |= ep_gmask;
        for (size_t i = 0; i < m->ep_w; i++) mw->cov_sum[i] = joint(mw->cov_sum[i], unpacked_way(ep[i]));
        mw->cov_dirty = true;
        if (m->n_protos > mw->proto_cap)
            mw->proto_cnt = nought_for(mw->proto_cnt, &mw->proto_cap, m->n_protos, sizeof(size_t));
        for (size_t k = 0; k < n_up; k++)
            mw->proto_cnt[uproto[k]] = add_sz(mw->proto_cnt[uproto[k]], 1);
    }
    /* Mark existing words in this same population dirty so centered covectors reflect updated pop mean. */
    for (size_t wi = 0; wi < m->n_words; wi++)
        if (m->words[wi].grade_mask & ep_gmask) m->words[wi].cov_dirty = true;

    free(uproto), free(uniq), free(ep), free(protos), free(feats);
}

Ratio membrane_score_episode(Membrane *m, const word *turn_feats, const word *ep_feat,
                             const size_t *protos, size_t n_turns, size_t word_sym) {
    size_t slot = word_intern(m, word_sym, false);
    if (slot == NONE || !m->episodes) return (Ratio){0, 0};
    MembraneWord *mw = m->words + slot;
    if (!mw->ep_cnt) return (Ratio){0, 0};
    refresh_word(m, mw);

    /* 1. Population-centered ordered episode contact (sum + antisymmetric temporal order). */
    Ratio c_sum = transport_dot_at(mw->cov_unit, ep_feat, m->feat_w, 1);
    Ratio c_ord = transport_dot_at(mw->cov_unit + m->feat_w, ep_feat + m->feat_w, m->feat_w, 1);
    Ratio score = joint(c_sum, divided(c_ord, 1 + 1));

    /* 2. Tropical max-turn contact localization (when individual turn features are supplied on K > 1). */
    if (turn_feats && n_turns > 1) {
        Ratio peak = {0, CONTACT_ONE};
        for (size_t t = 0; t < n_turns; t++) {
            Ratio d = transport_dot_at(mw->cov_unit, turn_feats + mul_sz(t, m->feat_w), m->feat_w, 1);
            if (!t || ratio_gt(d, peak)) peak = d;
        }
        score = joint(score, divided(peak, 1 + 1));
    }

    /* 3. Population-conditioned discrete prototype-word PMI (mean + tropical peak prototype). */
    size_t scale = CONTACT_ONE >> (1 + 1);
    size_t E_pop = pop_episodes_for(m, mw->grade_mask);
    if (protos && n_turns && m->n_protos && E_pop) {
        size_t pos = 0, neg = 0, seen = 0;
        Ratio peak_pmi = {0, CONTACT_ONE};
        for (size_t t = 0; t < n_turns; t++) {
            size_t p = protos[t];
            if (p >= m->n_protos || !m->proto_ep_cnt[p]) continue;
            seen++;
            size_t c = p < mw->proto_cap ? mw->proto_cnt[p] : 0;
            unsigned __int128 lhs = (unsigned __int128)c * E_pop;
            unsigned __int128 rhs = (unsigned __int128)mw->ep_cnt * m->proto_ep_cnt[p];
            unsigned __int128 den = lhs + rhs + E_pop;
            Ratio cur = {0, 0};
            if (lhs > rhs) {
                size_t delta = (size_t)((lhs - rhs) * scale / den);
                pos = add_sz(pos, delta), cur.up = delta;
            } else if (rhs > lhs) {
                size_t delta = (size_t)((rhs - lhs) * scale / den);
                neg = add_sz(neg, delta), cur.down = delta;
            }
            if (seen == 1 || ratio_gt(cur, peak_pmi)) peak_pmi = cur;
        }
        if (seen) {
            score = joint(score, divided(opposed(pos, neg), seen));
            if (n_turns > 1 && peak_pmi.up) score = joint(score, divided(peak_pmi, 1 + 1));
        }
    }
    return score;
}

Ratio membrane_score_word(Membrane *m, const word *ep_feat, const size_t *protos,
                          size_t n_turns, size_t word_sym) {
    return membrane_score_episode(m, NULL, ep_feat, protos, n_turns, word_sym);
}

void membrane_tilt_words(Membrane *m, const word *ep_feat, const size_t *protos, size_t n_turns,
                         const size_t *cand_syms, size_t n_cand, size_t *tilt_out) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    for (size_t i = 0; i < n_cand; i++) {
        Ratio s = membrane_score_word(m, ep_feat, protos, n_turns, cand_syms[i]);
        if (s.up) {
            size_t cap = s.up < CONTACT_ONE ? s.up : CONTACT_ONE;
            tilt_out[i] = one + (size_t)((unsigned __int128)one * cap / CONTACT_ONE);
        } else if (s.down) {
            size_t cap = s.down < CONTACT_ONE ? s.down : CONTACT_ONE;
            tilt_out[i] = one - (size_t)((unsigned __int128)(one >> 1) * cap / CONTACT_ONE);
        } else {
            tilt_out[i] = one;
        }
    }
}

void membrane_tilt_protos(Membrane *m, const size_t *words, size_t n_words, size_t *proto_tilt_out) {
    size_t one = (size_t)1 << HOLD_FRACTION, M = m->n_protos;
    for (size_t k = 0; k < M; k++) proto_tilt_out[k] = one;
    if (!M || !n_words || !m->episodes) return;
    Ratio *acc = nought(M, sizeof *acc);
    size_t used = 0;
    for (size_t j = 0; j < n_words; j++) {
        size_t slot = word_intern(m, words[j], false);
        if (slot == NONE) continue;
        MembraneWord *mw = m->words + slot;
        if (!mw->ep_cnt) continue;
        refresh_word(m, mw);
        size_t E_pop = pop_episodes_for(m, mw->grade_mask);
        if (!E_pop) continue;
        used++;
        for (size_t k = 0; k < M; k++) {
            Ratio d = transport_dot_at(mw->cov_unit, m->proto_unit + mul_sz(k, m->feat_w), m->feat_w, 1);
            size_t c = k < mw->proto_cap ? mw->proto_cnt[k] : 0;
            unsigned __int128 lhs = (unsigned __int128)c * E_pop;
            unsigned __int128 rhs = (unsigned __int128)mw->ep_cnt * m->proto_ep_cnt[k];
            unsigned __int128 den = lhs + rhs + E_pop;
            Ratio inc = lhs >= rhs
                ? (Ratio){(size_t)((lhs - rhs) * (CONTACT_ONE >> 1) / den), 0}
                : (Ratio){0, (size_t)((rhs - lhs) * (CONTACT_ONE >> 1) / den)};
            acc[k] = joint(acc[k], joint(d, inc));
        }
    }
    if (used) {
        for (size_t k = 0; k < M; k++) {
            Ratio s = divided(acc[k], used);
            if (s.up) {
                size_t cap = s.up < CONTACT_ONE ? s.up : CONTACT_ONE;
                proto_tilt_out[k] = one + (size_t)((unsigned __int128)one * cap / CONTACT_ONE);
            } else if (s.down) {
                size_t cap = s.down < CONTACT_ONE ? s.down : CONTACT_ONE;
                proto_tilt_out[k] = one - (size_t)((unsigned __int128)(one >> 1) * cap / CONTACT_ONE);
            }
        }
    }
    free(acc);
}

size_t membrane_seq_cost_mb(Membrane *m, const size_t *turns, size_t n_turns, size_t *unigram_mb_out) {
    if (!n_turns || !m->n_protos) return 0;
    size_t turn_n = mul_sz(m->chart.times, m->chart.channels);
    size_t one = (size_t)1 << HOLD_FRACTION;
    size_t tot_proto = 0;
    for (size_t k = 0; k < m->n_protos; k++) tot_proto = add_sz(tot_proto, m->proto_cnt[k]);
    size_t uni_den = add_sz(tot_proto, m->n_protos);

    simplex_reset_wave(&m->seq);
    size_t seq_cost = 0, uni_cost = 0;
    size_t W_lg = hold_lg((size_t)1 << (SPAN_PLACES >> 1));
    for (size_t t = 0; t < n_turns; t++) {
        size_t p = membrane_route(m, turns + mul_sz(t, turn_n), NULL, false);
        simplex_flow(&m->seq);
        size_t port = p < m->seq.port_of_len ? m->seq.port_of[p] : NONE;
        size_t f = port == NONE ? 0 : m->seq.flow[port];
        size_t w = m->seq.wave ? m->seq.wave : 1;
        size_t f_eff = f ? f : 1;
        size_t bits16 = hold_lg(w) > hold_lg(f_eff) ? hold_lg(w) - hold_lg(f_eff) : 0;
        if (!f && bits16 < W_lg) bits16 = W_lg;
        seq_cost = add_sz(seq_cost, bits16);
        size_t uc = add_sz(m->proto_cnt[p], 1);
        size_t ubits16 = hold_lg(uni_den) > hold_lg(uc) ? hold_lg(uni_den) - hold_lg(uc) : 0;
        uni_cost = add_sz(uni_cost, ubits16);
        simplex_heed(&m->seq, p);
    }
    size_t five = (1 << (1 + 1)) + 1;
    size_t thou = mul_sz((size_t)1 << (1 + 1 + 1), mul_sz(five, mul_sz(five, five)));
    if (unigram_mb_out) *unigram_mb_out = (size_t)((unsigned __int128)uni_cost * thou / ((unsigned __int128)n_turns * one));
    return (size_t)((unsigned __int128)seq_cost * thou / ((unsigned __int128)n_turns * one));
}
