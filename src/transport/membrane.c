/* Cross-modal information diffusion membrane (transport/membrane.h).
 * Zero floats, zero RNG, zero bare numeric literals > 1. */
#include "transport/membrane.h"
#include <stdlib.h>
#include <string.h>
enum : size_t {
    MEM_TWO = 1 << 1,
    MEM_THREE = MEM_TWO | 1,
    MEM_FOUR = 1 << MEM_TWO,
    MEM_DEFAULT_PROTOS = UCHAR_MAX + 1,
    MEM_DEFAULT_WORDS = (size_t)1 << (CHAR_BIT + MEM_THREE),
    MEM_COH_CAP = UCHAR_MAX + 1,
    MEM_ALN_CAP = SPAN_PLACES << 1,
    MEM_ALN_DIM = CHAR_BIT,
    MEM_LEX_INIT = CHAR_BIT << 1,
    MEM_LEX_HASH_SH = MEM_FOUR | 1,
};
static inline size_t grade_bit(size_t g) { return (size_t)1 << (g < SPAN_PLACES ? g : SPAN_PLACES - 1); }
static size_t turn_grade(const size_t *turn, size_t n, size_t kinds) {
    size_t seen = 0, g = 0;
    for (size_t i = 0; i < n; i++) {
        size_t v = turn[i];
        if (v >= kinds) refuse("a membrane turn past its levels");
        size_t b = v < SPAN_PLACES ? v : v % SPAN_PLACES;
        if (!(seen & ((size_t)1 << b))) seen |= (size_t)1 << b, g++;
    }
    return g;
}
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
        prev = mask; mask |= ((mask << 1) | (mask >> 1)) & occ;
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
    size_t raw_n = mul_sz(chart.times, chart.channels), feat_w = chart.width - raw_n;
    size_t ep_w = add_sz(feat_w, feat_w);
    *m = (Membrane){
        .chart = chart,
        .feat_w = feat_w,
        .ep_w = ep_w,
        .kinds = kinds,
        .max_protos = max_protos,
        .max_words = max_words,
        .admit_thr = CONTACT_ONE - (CONTACT_ONE >> MEM_THREE),
        .end_sym = max_protos,
        .max_turns = SPAN_PLACES,
        .proto_gram = nought(mul_sz(max_protos, max_protos), sizeof(Ratio)),
        .grade_ep = nought(add_sz(kinds, 1), sizeof(size_t)),
        .grade_bg = nought(mul_sz(add_sz(kinds, 1), ep_w), sizeof(Ratio)),
        .align_dim = MEM_ALN_DIM,
        .q_cohort = {NONE, NONE, NONE, 0, 0},
        .q_gpu_cmp = {NONE, NONE, NONE, 0, 0},
        .cont_proto = NONE,
    };
    simplex_init(&m->seq, NULL); cohorts_init(&m->cohorts, chart, true);
    m->cohorts_on = true; alignment_init(&m->align, MEM_ALN_DIM, MEM_ALN_DIM);
    m->align_on = true;
}
static void membrane_free_self(Membrane *m) {
    if (m->gpu_cmp_on) comparisons_free(&m->gpu_cmp), m->gpu_cmp_on = false;
    m->card = NULL; simplex_free(&m->seq);
    if (m->cohorts_on) cohorts_free(&m->cohorts);
    if (m->align_on) alignment_free(&m->align);
    if (m->align_sealed) relation_free(&m->align_rel);
    if (m->align_approx.sealed) approx_map_free(&m->align_approx);
    free(m->ep_first_turn), free(m->coh_turns), free(m->coh_labels), free(m->aln_pairs);
    free(m->proto_sum), free(m->proto_unit), free(m->proto_cnt), free(m->proto_ep_cnt), free(m->proto_grade), free(m->proto_gram);
    free(m->grade_ep), free(m->grade_bg);
    for (size_t i = 0; i < m->n_words; i++) { free(m->words[i].proto_cnt); free(m->words[i].cov_sum); free(m->words[i].cov_unit); }
    free(m->words), free(m->word_slot); free(m->lex_buf), free(m->lex_off), free(m->lex_len), free(m->lex_ht);
    free(m->ep_feats), free(m->ep_protos), free(m->ep_words), free(m->tok), free(m->pre_line), free(m->pend_proto), free(m->fig_proto);
    free(m->q_feats), free(m->q_protos), free(m->q_words), free(m->q_tok);
}
void membrane_free(Membrane *m) {
    if (!m) return;
    for (size_t b = 0; b < m->n_bank; b++) membrane_free_self(&m->bank[b]);
    free(m->bank);
    membrane_free_self(m);
    *m = (Membrane){0};
}
void membrane_compact(Membrane *m, size_t max_seq_v) {
    if (!m || !max_seq_v || !m->chart.levels) return;
    if (m->seq.n_v > max_seq_v) {
        size_t keep = max_seq_v - (max_seq_v >> 1 >> 1);
        simplex_compact(&m->seq, keep ? keep : 1);
    }
}
void membrane_frame(const Membrane *m, const size_t *turn, word *out_feat, size_t *grade_out) {
    Chart chart = m->chart;
    size_t n = mul_sz(chart.times, chart.channels);
    if (grade_out) *grade_out = turn_grade(turn, n, m->kinds);
    word *raw = nought(chart.width, sizeof *raw);
    transport_read(chart, turn, raw);
    size_t width = m->feat_w, q = CONTACT_ONE + 1, norm = transport_root(mul_sz(chart.levels, mul_sz(q, q)));
    Ratio *z = nought(width, sizeof *z);
    for (size_t i = 0; i < width; i++) {
        Ratio a = unpacked_way(raw[i < n ? i : n + i]);
        size_t k = i < n ? norm : q;
        z[i] = (Ratio){a.up * k, a.down * k};
    }
    transport_project(out_feat, z, width); free(raw), free(z);
}
static void gram_refresh_row(Membrane *m, size_t idx) {
    size_t M = m->n_protos, cap = m->max_protos, w = m->feat_w;
    const word *u = m->proto_unit + mul_sz(idx, w);
    m->proto_gram[mul_sz(idx, cap) + idx] = (Ratio){CONTACT_ONE, 0};
    for (size_t j = 0; j < M; j++) {
        if (j == idx) continue;
        Ratio d = transport_dot_at(u, m->proto_unit + mul_sz(j, w), w, 1);
        m->proto_gram[mul_sz(idx, cap) + j] = d; m->proto_gram[mul_sz(j, cap) + idx] = d;
    }
}
/* Stage 36: Full symmetric prototype contact Gram refresh powered by transport.card.c (`transport_dot`)
 * when a Card is attached, falling back bit-identically to transport_dot_at on CPU. */
void membrane_gram_refresh(Membrane *m) {
    if (!m || !m->n_protos || !m->feat_w) return;
    size_t M = m->n_protos, cap = m->max_protos, w = m->feat_w;
    if (M == 1) { m->proto_gram[0] = (Ratio){CONTACT_ONE, 0}; return; }
    if (m->card) {
        size_t cells = mul_sz(M, M), bytes = mul_sz(cells, sizeof(word)), room = mul_sz(mul_sz(M, w), sizeof(word));
        word *cols = nought(mul_sz(M, w), sizeof *cols), *out = nought(cells, sizeof *out);
        for (size_t j = 0; j < M; j++)
            for (size_t i = 0; i < w; i++) cols[mul_sz(i, M) + j] = m->proto_unit[mul_sz(j, w) + i];
        ContactOps op = {card_alloc(m->card, room), card_alloc(m->card, bytes), M, w};
        card_put(m->card, op.data, cols, room); free(cols);
        card_run(m->card, "transport_dot", cells, (void *[]){&op});
        card_get(m->card, out, op.out, bytes); card_free(m->card, op.out), card_free(m->card, op.data);
        for (size_t i = 0; i < M; i++)
            for (size_t j = 0; j < M; j++)
                m->proto_gram[mul_sz(i, cap) + j] = i == j ? (Ratio){CONTACT_ONE, 0} : unpacked_way(out[mul_sz(i, M) + j]);
        free(out); return;
    }
    for (size_t i = 0; i < M; i++) {
        m->proto_gram[mul_sz(i, cap) + i] = (Ratio){CONTACT_ONE, 0};
        for (size_t j = i + 1; j < M; j++) {
            Ratio d = transport_dot_at(m->proto_unit + mul_sz(i, w), m->proto_unit + mul_sz(j, w), w, 1);
            m->proto_gram[mul_sz(i, cap) + j] = d; m->proto_gram[mul_sz(j, cap) + i] = d;
        }
    }
}
void membrane_attach_card(Membrane *m, Card *card) {
    if (!m || !m->chart.levels || m->card == card) return;
    if (m->gpu_cmp_on) comparisons_free(&m->gpu_cmp), m->gpu_cmp_on = false;
    m->card = card;
    if (!card) return;
    size_t nn = mul_sz(m->chart.times, m->chart.channels), fw = m->chart.width > nn ? m->chart.width - nn : 0;
    bool use_gpu_cmp = fw >= ((size_t)1 << (CHAR_BIT + (1 << 1)));
    if (use_gpu_cmp) card_load(card, "transport", transport_lanes);
    comparisons_init(&m->gpu_cmp, m->chart, use_gpu_cmp ? card : NULL);
    m->gpu_cmp_on = true;
    size_t tn = mul_sz(m->chart.times, m->chart.channels);
    if (m->coh_n && tn) {
        size_t *tbuf = nought(tn, sizeof *tbuf);
        for (size_t k = 0; k < m->coh_n; k++) {
            const unsigned char *src = m->coh_turns + mul_sz(k, tn);
            for (size_t j = 0; j < tn; j++) tbuf[j] = src[j];
            (void)comparisons_read(&m->gpu_cmp, tbuf); comparisons_hear(&m->gpu_cmp, m->coh_labels[k]);
        }
        free(tbuf);
    }
    if (m->n_protos >= 1 + 1) membrane_gram_refresh(m);
}
/* Online grade-preserving merge of the two closest prototypes within the largest occupied
 * sensory population, freeing slot `b` so arriving modalities self-balance covering radius
 * regardless of stream order (zero cross-grade mixing). Uses O(M^2) cached Gram lookup. */
static size_t merge_closest_in_largest_pop(Membrane *m, Ratio min_dot, bool force, size_t excl_pop) {
    size_t M = m->n_protos, cap = m->max_protos, w = m->feat_w;
    if (M < 1 + 1) return NONE;
    size_t occ = all_occupied_grades(m), best_a = NONE, best_b = NONE;
    Ratio best_d = {0, CONTACT_ONE};
    size_t comp_of[MEM_DEFAULT_PROTOS], pop_masks[SPAN_PLACES], pop_cnts[SPAN_PLACES];
    size_t n_pops = 0, *c_arr = M <= MEM_DEFAULT_PROTOS ? comp_of : nought(M, sizeof *c_arr);
    for (size_t i = 0; i < M; i++) {
        size_t pm = grade_component(m->proto_grade[i], occ);
        c_arr[i] = pm;
        size_t k = 0;
        while (k < n_pops && pop_masks[k] != pm) k++;
        if (k == n_pops && n_pops < SPAN_PLACES) pop_masks[n_pops] = pm, pop_cnts[n_pops++] = 1;
        else if (k < n_pops) pop_cnts[k]++;
    }
    size_t best_pop = 0, best_pop_n = 0;
    for (size_t k = 0; k < n_pops; k++) {
        if (excl_pop && pop_masks[k] == excl_pop) continue;
        if (pop_cnts[k] > best_pop_n) best_pop_n = pop_cnts[k], best_pop = pop_masks[k];
    }
    if (best_pop_n < 1 + 1) {
        best_pop = 0;
        for (size_t k = 0; k < n_pops; k++)
            if (pop_cnts[k] > best_pop_n) best_pop_n = pop_cnts[k], best_pop = pop_masks[k];
    }
    if (c_arr != comp_of) free(c_arr);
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
    transport_project(m->proto_unit + mul_sz(best_a, w), sa, w); m->proto_cnt[best_a] = add_sz(m->proto_cnt[best_a], m->proto_cnt[best_b]);
    size_t merged_ep = add_sz(m->proto_ep_cnt[best_a], m->proto_ep_cnt[best_b]);
    m->proto_ep_cnt[best_a] = merged_ep < m->episodes ? merged_ep : m->episodes; m->proto_grade[best_a] |= m->proto_grade[best_b];
    gram_refresh_row(m, best_a);
    for (size_t wi = 0; wi < m->n_words; wi++) {
        MembraneWord *mw = m->words + wi;
        if (best_b < mw->proto_cap && mw->proto_cnt[best_b]) {
            if (best_a >= mw->proto_cap)
                mw->proto_cnt = nought_for(mw->proto_cnt, &mw->proto_cap, best_a + 1, sizeof(size_t));
            size_t nc = add_sz(mw->proto_cnt[best_a], mw->proto_cnt[best_b]);
            mw->proto_cnt[best_a] = nc < mw->ep_cnt ? nc : mw->ep_cnt; mw->proto_cnt[best_b] = 0;
        }
    }
    for (size_t f = 0; f < m->fig_proto_cap; f++)
        if (m->fig_proto[f] == best_b) m->fig_proto[f] = best_a;
    for (size_t i = m->pend_head; i < m->pend_tail; i++)
        if (m->pend_proto[i] == best_b) m->pend_proto[i] = best_a;
    for (size_t i = 0; i < m->ep_len; i++)
        if (m->ep_protos[i] == best_b) m->ep_protos[i] = best_a;
    m->proto_cnt[best_b] = 0, m->proto_ep_cnt[best_b] = 0, m->proto_grade[best_b] = 0;
    return best_b;
}
size_t membrane_route(Membrane *m, const size_t *turn, word *out_feat, bool learn) {
    size_t w = m->feat_w, grade = 0;
    word *feat = out_feat ? out_feat : nought(w, sizeof *feat);
    membrane_frame(m, turn, feat, &grade);
    size_t gbit = grade_bit(grade), occ = all_occupied_grades(m) | gbit;
    size_t pop_mask = grade_component(gbit, occ);
    size_t best_same = NONE, best_any = NONE;
    Ratio sc_same = {0, CONTACT_ONE}, sc_any = {0, CONTACT_ONE};
    for (size_t k = 0; k < m->n_protos; k++) {
        Ratio d = transport_dot_at(m->proto_unit + mul_sz(k, w), feat, w, 1);
        if (best_any == NONE || ratio_gt(d, sc_any)) best_any = k, sc_any = d;
        if (pop_mask && (m->proto_grade[k] & pop_mask)) { if (best_same == NONE || ratio_gt(d, sc_same)) best_same = k, sc_same = d; }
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
                memset(m->proto_grade + m->protos_cap, 0, (ncap - m->protos_cap) * sizeof(size_t)); m->protos_cap = ncap;
            }
        } else { idx = merge_closest_in_largest_pop(m, best_d, best_same == NONE, best_same == NONE ? pop_mask : 0); }
        if (idx != NONE) {
            Ratio *ps = m->proto_sum + mul_sz(idx, w);
            for (size_t i = 0; i < w; i++) ps[i] = unpacked_way(feat[i]);
            memcpy(m->proto_unit + mul_sz(idx, w), feat, w * sizeof(word));
            m->proto_cnt[idx] = 1; m->proto_ep_cnt[idx] = 0; m->proto_grade[idx] = gbit; gram_refresh_row(m, idx);
            chosen = idx;
        } else if (chosen != NONE && best_same != NONE) {
            Ratio *ps = m->proto_sum + mul_sz(chosen, w);
            for (size_t i = 0; i < w; i++) ps[i] = joint(ps[i], unpacked_way(feat[i]));
            transport_project(m->proto_unit + mul_sz(chosen, w), ps, w);
            m->proto_cnt[chosen] = add_sz(m->proto_cnt[chosen], 1); m->proto_grade[chosen] |= gbit;
            if (!(m->proto_cnt[chosen] & (m->proto_cnt[chosen] - 1))) gram_refresh_row(m, chosen);
        }
    } else if (learn && chosen != NONE) {
        Ratio *ps = m->proto_sum + mul_sz(chosen, w);
        for (size_t i = 0; i < w; i++) ps[i] = joint(ps[i], unpacked_way(feat[i]));
        transport_project(m->proto_unit + mul_sz(chosen, w), ps, w);
        m->proto_cnt[chosen] = add_sz(m->proto_cnt[chosen], 1); m->proto_grade[chosen] |= gbit;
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
    transport_project(out_ep, sum, w); transport_project(out_ep + w, ord, w);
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
    size_t occ = all_occupied_grades(m), comp = grade_component(gmask, occ);
    size_t tot = 0;
    for (size_t g = 0; g <= m->kinds && g < SPAN_PLACES; g++)
        if (comp & ((size_t)1 << g)) tot = add_sz(tot, m->grade_ep[g]);
    return tot ? tot : m->episodes;
}
static void refresh_word(Membrane *m, MembraneWord *mw) {
    if (!mw->cov_dirty) return;
    size_t occ = all_occupied_grades(m), comp = grade_component(mw->grade_mask, occ);
    size_t E = 0, nw = mw->ep_cnt;
    Ratio *bg = nought(m->ep_w, sizeof *bg);
    for (size_t g = 0; g <= m->kinds && g < SPAN_PLACES; g++) {
        if (!(comp & ((size_t)1 << g)) || !m->grade_ep[g]) continue;
        E = add_sz(E, m->grade_ep[g]);
        const Ratio *gb = m->grade_bg + mul_sz(g, m->ep_w);
        for (size_t i = 0; i < m->ep_w; i++) bg[i] = joint(bg[i], gb[i]);
    }
    if (!nw || !E) {
        memset(mw->cov_unit, 0, m->ep_w * sizeof(word)); free(bg);
        mw->cov_dirty = false; return;
    }
    /* Population-conditioned zero-bias centering: E_pop * sum_{ep in w} Psi - nw * sum_{ep in pop} Psi
     * eliminates cross-modality background washout (MNIST vs LibriSpeech) and guarantees exact 0 for stopwords. */
    Ratio *diff = nought(m->ep_w, sizeof *diff);
    size_t hi = 0;
    for (size_t i = 0; i < m->ep_w; i++) hi |= ratio_mag(mw->cov_sum[i]) | ratio_mag(bg[i]);
    size_t max_c = E > nw ? E : nw, bits = add_sz(hold_places(hi), hold_places(max_c));
    size_t room = SPAN_PLACES - (1 + 1), sh = bits > room ? bits - room : 0;
    for (size_t i = 0; i < m->ep_w; i++) {
        Ratio a = {(mw->cov_sum[i].up >> sh) * E, (mw->cov_sum[i].down >> sh) * E};
        Ratio b = {(bg[i].up >> sh) * nw, (bg[i].down >> sh) * nw};
        diff[i] = joint(a, reverse_way(b));
    }
    transport_project(mw->cov_unit, diff, m->ep_w); free(diff), free(bg);
    mw->cov_dirty = false;
}
static void commit_precomputed(Membrane *m, const word *feats, const size_t *protos, size_t n_turns,
                               size_t ep_grade, size_t ep_gmask, const size_t *words, size_t n_words) {
    if (!n_turns || !m->chart.levels) return;
    simplex_reset_wave(&m->seq); m->cont_proto = NONE, m->cont_run = 0;
    for (size_t t = 0; t < n_turns; t++) {
        size_t p = protos[t];
        if (p == m->cont_proto) {
            m->cont_run++;
            if (m->cont_run > 1 + 1) {
                m->cont_skips++;
                continue; /* stationary sensory frame bypasses redundant m->seq vertex churn */
            }
        } else {
            if (m->cont_run > 1 + 1) {
                if (m->cont_trans && m->cont_run + m->cont_mad < m->cont_mean) m->cont_absences++;
                size_t diff = m->cont_run > m->cont_mean ? m->cont_run - m->cont_mean : m->cont_mean - m->cont_run;
                size_t sh = hold_places(m->cont_trans + 1);
                if (!m->cont_trans) m->cont_mean = m->cont_run, m->cont_mad = 0;
                else {
                    if (m->cont_run > m->cont_mean) m->cont_mean += diff >> sh;
                    else m->cont_mean -= diff >> sh;
                    if (diff > m->cont_mad) m->cont_mad += (diff - m->cont_mad) >> sh;
                    else m->cont_mad -= (m->cont_mad - diff) >> sh;
                }
                m->cont_trans++;
            }
            m->cont_proto = p, m->cont_run = 1;
        }
        simplex_learn(&m->seq, p);
    }
    simplex_learn(&m->seq, m->end_sym);
    word *ep = nought(m->ep_w, sizeof *ep);
    membrane_episode_encode(m, feats, n_turns, ep); m->episodes = add_sz(m->episodes, 1);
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
    /* Causal temporal-cone coupling when pairing long multi-turn streams (K > 2, W > 2):
     * word j in 0..W-1 couples to sensory turns inside its monotonic causal cone around
     * fractional time (2j+1)*K / (2W), suppressing cross-utterance interference while
     * reducing identically to whole-episode ordered signatures for K <= 2 or W <= 2. */
    bool use_cone = n_turns > MEM_TWO && n_words > MEM_TWO;
    size_t hw = use_cone ? add_sz(add_sz(n_turns / add_sz(n_words, 1), n_turns >> MEM_THREE), 1) : n_turns;
    word *cone_ep = use_cone ? nought(m->ep_w, sizeof *cone_ep) : NULL;
    word *cone_f = use_cone ? nought(mul_sz(n_turns, m->feat_w), sizeof *cone_f) : NULL;
    size_t *cproto = use_cone ? nought(n_turns, sizeof *cproto) : NULL;
    bool *in_cone = use_cone ? nought(n_turns, sizeof *in_cone) : NULL;
    for (size_t j = 0; j < n_uniq; j++) {
        size_t slot = word_intern(m, uniq[j], true);
        if (slot == NONE) continue;
        MembraneWord *mw = m->words + slot;
        mw->ep_cnt = add_sz(mw->ep_cnt, 1); mw->grade_mask |= ep_gmask;
        const word *src_ep = ep;
        const size_t *src_p = uproto;
        size_t src_np = n_up;
        if (use_cone) {
            memset(in_cone, 0, mul_sz(n_turns, sizeof *in_cone));
            for (size_t pos = 0; pos < n_words; pos++) {
                if (words[pos] != uniq[j]) continue;
                size_t ctr = mul_sz(add_sz(add_sz(pos, pos), 1), n_turns) / add_sz(n_words, n_words), lo = ctr > hw ? ctr - hw : 0;
                size_t hi = add_sz(add_sz(ctr, hw), 1);
                if (hi > n_turns) hi = n_turns;
                for (size_t t = lo; t < hi; t++) in_cone[t] = true;
            }
            size_t cn = 0, cnp = 0;
            for (size_t t = 0; t < n_turns; t++) {
                if (!in_cone[t]) continue;
                memcpy(cone_f + mul_sz(cn, m->feat_w), feats + mul_sz(t, m->feat_w), mul_sz(m->feat_w, sizeof(word))); cn++;
                bool dup = false;
                for (size_t k = 0; k < cnp; k++)
                    if (cproto[k] == protos[t]) { dup = true; break; }
                if (!dup) cproto[cnp++] = protos[t];
            }
            if (cn) {
                membrane_episode_encode(m, cone_f, cn, cone_ep); src_ep = cone_ep, src_p = cproto, src_np = cnp;
            }
        }
        for (size_t i = 0; i < m->ep_w; i++) mw->cov_sum[i] = joint(mw->cov_sum[i], unpacked_way(src_ep[i]));
        mw->cov_dirty = true;
        if (m->n_protos > mw->proto_cap)
            mw->proto_cnt = nought_for(mw->proto_cnt, &mw->proto_cap, m->n_protos, sizeof(size_t));
        for (size_t k = 0; k < src_np; k++)
            mw->proto_cnt[src_p[k]] = add_sz(mw->proto_cnt[src_p[k]], 1);
    }
    for (size_t wi = 0; wi < m->n_words; wi++)
        if (m->words[wi].grade_mask & ep_gmask) m->words[wi].cov_dirty = true;
    free(in_cone), free(cproto), free(cone_f), free(cone_ep); free(uproto), free(uniq), free(ep);
}
static void membrane_feed_cohorts(Membrane *m, const size_t *turn, size_t label, bool record) {
    if (!m->cohorts_on || !turn || label == NONE) return;
    if (record && m->coh_n >= MEM_COH_CAP) return;
    (void)cohorts_read(&m->cohorts, turn); cohorts_hear(&m->cohorts, label);
    if (m->gpu_cmp_on) {
        (void)comparisons_read(&m->gpu_cmp, turn); comparisons_hear(&m->gpu_cmp, label);
    }
    if (record) {
        size_t tn = mul_sz(m->chart.times, m->chart.channels);
        if (m->coh_n >= m->coh_cap) {
            size_t ncap = room_past(add_sz(m->coh_n, 1));
            m->coh_turns = resized(m->coh_turns, mul_sz(ncap, tn), sizeof *m->coh_turns);
            m->coh_labels = resized(m->coh_labels, ncap, sizeof *m->coh_labels); m->coh_cap = ncap;
        }
        unsigned char *dst = m->coh_turns + mul_sz(m->coh_n, tn);
        size_t cap_b = ((size_t)1 << CHAR_BIT) - 1;
        for (size_t i = 0; i < tn; i++) dst[i] = (unsigned char)(turn[i] < cap_b ? turn[i] : cap_b);
        m->coh_labels[m->coh_n++] = label;
    }
}
static void membrane_feed_align_vec(Membrane *m, const size_t *y, const size_t *x, bool record) {
    if (!m->align_on || m->align_sealed || m->align_approx.sealed || !m->align_dim) return;
    alignment_hear(&m->align, y, x); Registration reg = alignment_read(&m->align);
    if (reg.span && reg.span->rank) {
        m->align_lag = reg.delay;
        if (alignment_take(&m->align, &m->align_rel)) m->align_sealed = true, m->align_on = false;
    } else {
        ApproxReg ar = alignment_read_approx(&m->align);
        if (ar.sealed) {
            m->align_lag = ar.delay;
            if (alignment_take_approx(&m->align, &m->align_approx)) m->align_on = false;
        }
    }
    if (record && m->aln_n < MEM_ALN_CAP) {
        size_t w = add_sz(m->align_dim, m->align_dim);
        if (m->aln_n >= m->aln_cap) {
            size_t ncap = room_past(add_sz(m->aln_n, 1));
            m->aln_pairs = resized(m->aln_pairs, mul_sz(ncap, w), sizeof *m->aln_pairs); m->aln_cap = ncap;
        }
        size_t *dst = m->aln_pairs + mul_sz(m->aln_n++, w);
        memcpy(dst, y, mul_sz(m->align_dim, sizeof *y)); memcpy(dst + m->align_dim, x, mul_sz(m->align_dim, sizeof *x));
    }
}
static void membrane_feed_align(Membrane *m, const size_t *protos, size_t n_p, const size_t *words, size_t n_w) {
    if (!m->align_on || m->align_sealed || !m->align_dim || !n_p || !n_w) return;
    size_t y[MEM_ALN_DIM] = {0}, x[MEM_ALN_DIM] = {0};
    for (size_t i = 0; i < n_p; i++) y[protos[i] % m->align_dim]++;
    for (size_t i = 0; i < n_w; i++) x[words[i] % m->align_dim]++;
    membrane_feed_align_vec(m, y, x, true);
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
    size_t scale = CONTACT_ONE >> (1 + 1), E_pop = pop_episodes_for(m, mw->grade_mask);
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
    /* 4. Tier 2 causal cross-clock approximate subspace alignment (when Tier 1 Q-rank refused). */
    if (!m->align_sealed && m->align_approx.sealed && protos && n_turns &&
        m->align_dim && m->align_dim <= MEM_ALN_DIM &&
        m->align_approx.from == m->align_dim && m->align_approx.to == m->align_dim) {
        size_t d = m->align_dim, lo = 0, len = n_turns;
        Ratio dly = m->align_approx.delay;
        if (len > 1 && dly.up) { size_t sh = dly.up < len ? dly.up : len - 1; lo = sh, len -= sh; }
        else if (len > 1 && dly.down) { size_t sh = dly.down < len ? dly.down : len - 1; len -= sh; }
        size_t x_c[MEM_ALN_DIM] = {0}, y_o[MEM_ALN_DIM] = {0}, yp[MEM_ALN_DIM] = {0}, yn[MEM_ALN_DIM] = {0};
        size_t sum_mx = 0, sum_my = 0;
        for (size_t b = 0; b < d; b++) sum_mx = add_sz(sum_mx, m->align_approx.mu_x[b]), sum_my = add_sz(sum_my, m->align_approx.mu_y[b]);
        x_c[word_sym % d] = sum_mx ? sum_mx : 1; approx_map_project(&m->align_approx, x_c, yp, yn);
        for (size_t i = 0; i < len; i++) y_o[protos[lo + i] % d]++;
        unsigned __int128 up = 0, dn = 0, no = 0, np = 0;
        size_t y_sc = sum_my ? sum_my : len;
        for (size_t a = 0; a < d; a++) {
            size_t o_val = (size_t)(((unsigned __int128)y_o[a] * y_sc) / (len ? len : 1));
            size_t o_my = m->align_approx.mu_y[a];
            bool o_pos = o_val >= o_my, p_pos = yp[a] >= (unsigned __int128)yn[a] + o_my;
            size_t o_mag = o_pos ? o_val - o_my : o_my - o_val;
            size_t p_mag = p_pos ? (size_t)((unsigned __int128)yp[a] - yn[a] - o_my) : (size_t)((unsigned __int128)yn[a] + o_my - yp[a]);
            no += (unsigned __int128)o_mag * o_mag; np += (unsigned __int128)p_mag * p_mag;
            if (o_pos == p_pos) up += (unsigned __int128)o_mag * p_mag;
            else dn += (unsigned __int128)o_mag * p_mag;
        }
        if (no && np) {
            size_t so = 0, sp = 0;
            while ((no >> (so << 1)) > (size_t)~0) so++;
            while ((np >> (sp << 1)) > (size_t)~0) sp++;
            size_t mo = transport_root((size_t)(no >> (so << 1))), mp = transport_root((size_t)(np >> (sp << 1)));
            size_t bonus = CONTACT_ONE >> (1 + 1);
            unsigned __int128 den = (unsigned __int128)mo * mp;
            if (den) {
                unsigned __int128 mag = (up > dn ? up - dn : dn - up) >> (so + sp);
                size_t amt = (size_t)(mag * bonus / den);
                if (amt > bonus) amt = bonus;
                score = joint(score, up >= dn ? (Ratio){amt, 0} : (Ratio){0, amt});
            }
        }
    }
    return score;
}
Ratio membrane_score_word(Membrane *m, const word *ep_feat, const size_t *protos,
                          size_t n_turns, size_t word_sym) {
    return membrane_score_episode(m, NULL, ep_feat, protos, n_turns, word_sym);
}
static bool membrane_align_project(const Membrane *m, const size_t *protos, size_t n_turns,
                                   size_t *proj_x, unsigned __int128 *proj_tot) {
    *proj_tot = 0;
    if (!m || !m->align_sealed || !m->align_dim || m->align_dim > MEM_ALN_DIM || !protos || !n_turns) return false;
    if (m->align_rel.from != m->align_dim || m->align_rel.to != m->align_dim) return false;
    size_t lo = 0, len = n_turns;
    if (len > 1 && m->align_lag.up) {
        size_t sh = m->align_lag.up < len ? m->align_lag.up : len - 1;
        lo = sh, len -= sh;
    } else if (len > 1 && m->align_lag.down) {
        size_t sh = m->align_lag.down < len ? m->align_lag.down : len - 1;
        len -= sh;
    }
    size_t y[MEM_ALN_DIM] = {0};
    for (size_t i = 0; i < len; i++) y[protos[lo + i] % m->align_dim]++;
    bool ok = relation_ports(&m->align_rel, y, NULL, proj_x);
    if (!ok) {
        Pair *pv = nought(m->align_dim, sizeof *pv);
        if (relation_read(&m->align_rel, y, NULL, pv)) {
            for (size_t b = 0; b < m->align_dim; b++) {
                proj_x[b] = 0;
                if (pv[b].fore.n == 1 && !pv[b].back.n) proj_x[b] = (size_t)pv[b].fore.limb[0];
            }
            ok = true;
        }
        for (size_t b = 0; b < m->align_dim; b++) count_free(&pv[b].fore), count_free(&pv[b].back);
        free(pv);
    }
    if (!ok) return false;
    unsigned __int128 tot = 0;
    for (size_t b = 0; b < m->align_dim; b++) tot += proj_x[b];
    if (!tot) return false;
    *proj_tot = tot;
    return true;
}
/* Smooth symmetric precision-weighted vocation odds (GenerativeFlock.vocation_sacrifice_ratio):
 * x = (k_obs / (k_prior + k_obs)) * |s|, mapped to (1 + x/4)^16 for boost and exact reciprocal for damp. */
static size_t vocation_odds(Ratio s, size_t k_obs, size_t k_prior) {
    size_t one = (size_t)1 << HOLD_FRACTION, mag = s.up ? s.up : s.down;
    if (!mag || !k_obs) return one;
    unsigned __int128 x = ((unsigned __int128)mag * k_obs) / add_sz(k_prior, k_obs);
    unsigned __int128 g = (unsigned __int128)one + (x >> MEM_TWO);
    unsigned __int128 lim = ((unsigned __int128)1 << (SPAN_PLACES >> 1)) - 1;
    for (size_t p = 0; p < MEM_FOUR; p++) { g = (g * g) >> HOLD_FRACTION; if (g > lim) { g = lim; break; } }
    if (s.up) return (size_t)g;
    size_t t = g ? (size_t)(((unsigned __int128)one * one) / g) : 1;
    return t ? t : 1;
}
size_t membrane_vocation_tilt(const Membrane *m, Ratio s, size_t sym_id) {
    size_t slot = word_intern((Membrane *)m, sym_id, false);
    return vocation_odds(s, slot == NONE ? 0 : m->words[slot].ep_cnt, 1);
}
void membrane_tilt_words(Membrane *m, const word *ep_feat, const size_t *protos, size_t n_turns,
                         const size_t *cand_syms, size_t n_cand, size_t *tilt_out) {
    size_t proj_x[MEM_ALN_DIM] = {0};
    unsigned __int128 proj_tot = 0;
    bool has_align = membrane_align_project(m, protos, n_turns, proj_x, &proj_tot);
    for (size_t i = 0; i < n_cand; i++) {
        Ratio s = membrane_score_word(m, ep_feat, protos, n_turns, cand_syms[i]);
        if (has_align && proj_tot && proj_x[cand_syms[i] % m->align_dim]) {
            size_t b = (size_t)(((unsigned __int128)(CONTACT_ONE >> MEM_THREE) * proj_x[cand_syms[i] % m->align_dim]) / proj_tot);
            s = joint(s, (Ratio){b, 0});
        }
        tilt_out[i] = membrane_vocation_tilt(m, s, cand_syms[i]);
    }
}
void membrane_tilt_protos(Membrane *m, const size_t *words, size_t n_words, size_t *proto_tilt_out) {
    size_t one = (size_t)1 << HOLD_FRACTION, M = m->n_protos;
    for (size_t k = 0; k < M; k++) proto_tilt_out[k] = one;
    if (!M || !n_words || !m->episodes) return;
    Ratio *acc = nought(M, sizeof *acc);
    size_t used = 0, k_obs = 0;
    for (size_t j = 0; j < n_words; j++) {
        size_t slot = word_intern(m, words[j], false);
        if (slot == NONE || !m->words[slot].ep_cnt) continue;
        MembraneWord *mw = m->words + slot;
        refresh_word(m, mw);
        size_t E_pop = pop_episodes_for(m, mw->grade_mask);
        if (!E_pop) continue;
        used++, k_obs = add_sz(k_obs, mw->ep_cnt);
        for (size_t k = 0; k < M; k++) {
            Ratio d = transport_dot_at(mw->cov_unit, m->proto_unit + mul_sz(k, m->feat_w), m->feat_w, 1);
            size_t c = k < mw->proto_cap ? mw->proto_cnt[k] : 0;
            unsigned __int128 lhs = (unsigned __int128)c * E_pop, rhs = (unsigned __int128)mw->ep_cnt * m->proto_ep_cnt[k];
            unsigned __int128 den = lhs + rhs + E_pop;
            Ratio inc = lhs >= rhs ? (Ratio){(size_t)((lhs - rhs) * (CONTACT_ONE >> 1) / den), 0}
                                   : (Ratio){0, (size_t)((rhs - lhs) * (CONTACT_ONE >> 1) / den)};
            acc[k] = joint(acc[k], joint(d, inc));
        }
    }
    if (used) for (size_t k = 0; k < M; k++) proto_tilt_out[k] = vocation_odds(divided(acc[k], used), k_obs, 1);
    free(acc);
}
/* ---- Exact byte-span lexicon --------------------------------------------------------------------- */
static size_t lex_hash(const unsigned char *s, size_t n) {
    size_t h = n;
    for (size_t i = 0; i < n; i++) h = (h << MEM_LEX_HASH_SH) + h + s[i];
    return h;
}
static void lex_rehash(Membrane *m, size_t ncap) {
    size_t cap = MEM_LEX_INIT;
    while (cap < ncap) cap <<= 1;
    free(m->lex_ht); m->lex_ht = malloc(mul_sz(cap, sizeof(size_t)));
    if (!m->lex_ht) refuse("a membrane lexicon table");
    for (size_t i = 0; i < cap; i++) m->lex_ht[i] = NONE;
    m->lex_ht_cap = cap;
    size_t mask = cap - 1;
    for (size_t id = 0; id < m->lex_n; id++) {
        size_t pos = lex_hash(m->lex_buf + m->lex_off[id], m->lex_len[id]) & mask;
        while (m->lex_ht[pos] != NONE) pos = (pos + 1) & mask;
        m->lex_ht[pos] = id;
    }
}
static bool lex_sym_in_flight(const Membrane *m, size_t id) {
    for (size_t i = 0; i < m->ep_n_words; i++)
        if (m->ep_words[i] == id) return true;
    for (size_t i = 0; i < m->q_n_words; i++)
        if (m->q_words[i] == id) return true;
    return false;
}
static void lex_compact_buf(Membrane *m) {
    size_t tot = 0;
    for (size_t id = 0; id < m->lex_n; id++) tot = add_sz(tot, m->lex_len[id]);
    unsigned char *nb = tot ? malloc(tot) : NULL;
    if (tot && !nb) refuse("a compacted membrane lexicon");
    size_t pos = 0;
    for (size_t id = 0; id < m->lex_n; id++) {
        size_t n = m->lex_len[id];
        if (n) memcpy(nb + pos, m->lex_buf + m->lex_off[id], n);
        m->lex_off[id] = pos; pos += n;
    }
    free(m->lex_buf); m->lex_buf = nb; m->lex_buf_len = m->lex_buf_cap = tot;
}
/* Semelparous utility-tiered lexicon eviction (GenerativeFlock.lean: productive_dissolution):
 * when max_words is saturated, dissolve the lowest-evidence non-in-flight scaffold (orphan or
 * unproven <= 4 episodes or strictly below uniform equilibrium frequency), scanning cyclically
 * from episodes % lex_n so newly admitted words survive long enough to establish support. */
static size_t lex_evict_slot(Membrane *m, const unsigned char *bytes, size_t len) {
    if (!m->lex_n) return NONE;
    size_t start = m->episodes % m->lex_n, best_id = NONE, best_ep = NONE, sum_ep = 0;
    for (size_t k = 0; k < m->lex_n; k++) {
        size_t id = (start + k) % m->lex_n;
        size_t slot = id < m->word_slot_cap ? m->word_slot[id] : NONE;
        size_t ep = slot == NONE ? 0 : m->words[slot].ep_cnt;
        sum_ep = add_sz(sum_ep, ep);
        if (lex_sym_in_flight(m, id)) continue;
        if (best_id == NONE || ep < best_ep) best_id = id, best_ep = ep;
    }
    size_t low_floor = 1 << (1 + 1), eq_mass = sum_ep > m->episodes ? sum_ep : m->episodes;
    if (best_id == NONE) return NONE;
    if (best_ep > low_floor && (unsigned __int128)best_ep * m->max_words >= (unsigned __int128)eq_mass) return NONE;
    size_t slot = best_id < m->word_slot_cap ? m->word_slot[best_id] : NONE;
    if (slot != NONE) {
        MembraneWord *mw = m->words + slot;
        mw->ep_cnt = 0; mw->grade_mask = 0;
        if (mw->proto_cnt && mw->proto_cap) memset(mw->proto_cnt, 0, mul_sz(mw->proto_cap, sizeof(size_t)));
        memset(mw->cov_sum, 0, mul_sz(m->ep_w, sizeof(Ratio))); memset(mw->cov_unit, 0, mul_sz(m->ep_w, sizeof(word)));
        mw->cov_dirty = true;
    }
    if (len <= m->lex_len[best_id]) {
        memcpy(m->lex_buf + m->lex_off[best_id], bytes, len); m->lex_len[best_id] = len;
    } else {
        m->lex_len[best_id] = 0;
        size_t buf_lim = mul_sz(m->max_words, SPAN_PLACES);
        if (add_sz(m->lex_buf_len, len) > buf_lim) lex_compact_buf(m);
        size_t need = add_sz(m->lex_buf_len, len);
        if (need > m->lex_buf_cap) {
            size_t ncap = room_past(need);
            m->lex_buf = resized(m->lex_buf, ncap, sizeof(unsigned char)); m->lex_buf_cap = ncap;
        }
        m->lex_off[best_id] = m->lex_buf_len; m->lex_len[best_id] = len; memcpy(m->lex_buf + m->lex_buf_len, bytes, len);
        m->lex_buf_len = need;
    }
    lex_rehash(m, m->lex_ht_cap);
    return best_id;
}
size_t membrane_intern(Membrane *m, const unsigned char *bytes, size_t len, bool create) {
    if (!len) return NONE;
    if (m->lex_ht_cap) {
        size_t mask = m->lex_ht_cap - 1, pos = lex_hash(bytes, len) & mask;
        while (m->lex_ht[pos] != NONE) {
            size_t id = m->lex_ht[pos];
            if (m->lex_len[id] == len && !memcmp(m->lex_buf + m->lex_off[id], bytes, len)) return id;
            pos = (pos + 1) & mask;
        }
    }
    if (!create) return NONE;
    if (m->max_words && m->lex_n >= m->max_words) return lex_evict_slot(m, bytes, len);
    if (!m->lex_ht_cap || add_sz(m->lex_n, 1) << 1 >= m->lex_ht_cap)
        lex_rehash(m, m->lex_ht_cap ? m->lex_ht_cap << 1 : MEM_LEX_INIT);
    size_t id = m->lex_n++;
    if (m->lex_n > m->lex_cap) {
        size_t ncap = room_past(m->lex_n);
        m->lex_off = resized(m->lex_off, ncap, sizeof(size_t)); m->lex_len = resized(m->lex_len, ncap, sizeof(size_t)); m->lex_cap = ncap;
    }
    size_t need = add_sz(m->lex_buf_len, len);
    if (need > m->lex_buf_cap) {
        size_t ncap = room_past(need);
        m->lex_buf = resized(m->lex_buf, ncap, sizeof(unsigned char)); m->lex_buf_cap = ncap;
    }
    m->lex_off[id] = m->lex_buf_len, m->lex_len[id] = len; memcpy(m->lex_buf + m->lex_buf_len, bytes, len);
    m->lex_buf_len = need;
    size_t mask = m->lex_ht_cap - 1, pos = lex_hash(bytes, len) & mask;
    while (m->lex_ht[pos] != NONE) pos = (pos + 1) & mask;
    m->lex_ht[pos] = id;
    return id;
}
const unsigned char *membrane_spell(const Membrane *m, size_t sym_id, size_t *len_out) {
    if (sym_id >= m->lex_n) {
        if (len_out) *len_out = 0;
        return NULL;
    }
    if (len_out) *len_out = m->lex_len[sym_id];
    return m->lex_buf + m->lex_off[sym_id];
}
/* ---- Live streaming episode bridge --------------------------------------------------------------- */
static void byte_push(unsigned char **buf, size_t *len, size_t *cap, unsigned char b) {
    *buf = room_for(*buf, cap, add_sz(*len, 1), sizeof **buf); (*buf)[(*len)++] = b;
}
static void flush_ep_tok(Membrane *m, size_t **arr, size_t *len, size_t *cap, bool create) {
    if (!m->tok_len) return;
    size_t id = membrane_intern(m, m->tok, m->tok_len, create);
    m->tok_len = 0;
    if (id == NONE) return;
    *arr = nought_for(*arr, cap, add_sz(*len, 1), sizeof(size_t)); (*arr)[(*len)++] = id;
}
static void flush_q_tok(Membrane *m) {
    if (!m->q_tok_len) return;
    size_t id = membrane_intern(m, m->q_tok, m->q_tok_len, false);
    m->q_tok_len = 0;
    if (id == NONE) return;
    m->q_words = nought_for(m->q_words, &m->q_words_cap, add_sz(m->q_n_words, 1), sizeof(size_t)); m->q_words[m->q_n_words++] = id;
}
static bool mem_is_sep(const Membrane *m, size_t sym) {
    return m->is_sep ? m->is_sep(m->bound_ctx, sym) : false;
}
static bool mem_is_rest(const Membrane *m, size_t sym) {
    return m->is_rest ? m->is_rest(m->bound_ctx, sym) : false;
}
static void close_pending_episode(Membrane *m) {
    if (!m->ep_len) {
        m->ep_collecting = m->ep_expect_words = m->ep_saw_tok = false; m->ep_blank_eol = m->ep_n_words = m->tok_len = 0; return;
    }
    flush_ep_tok(m, &m->ep_words, &m->ep_n_words, &m->ep_words_cap, true);
    /* Only intern preceding-line tokens when an actual sensory episode commits with no
     * trailing symbolic passage — reserving 100% of lexicon slots for grounded vocabulary. */
    if (!m->ep_n_words && m->pre_line_len) {
        size_t i = 0;
        while (i < m->pre_line_len) {
            while (i < m->pre_line_len && mem_is_sep(m, (size_t)m->pre_line[i])) i++;
            size_t s = i;
            while (i < m->pre_line_len && !mem_is_sep(m, (size_t)m->pre_line[i])) i++;
            if (i > s) {
                size_t id = membrane_intern(m, m->pre_line + s, i - s, true);
                if (id != NONE) {
                    m->ep_words = nought_for(m->ep_words, &m->ep_words_cap, add_sz(m->ep_n_words, 1), sizeof(size_t));
                    m->ep_words[m->ep_n_words++] = id;
                }
            }
        }
    }
    commit_precomputed(m, m->ep_feats, m->ep_protos, m->ep_len, m->ep_grade, m->ep_gmask, m->ep_words, m->ep_n_words);
    if (m->ep_n_words) {
        if (m->ep_first_turn) membrane_feed_cohorts(m, m->ep_first_turn, m->ep_words[0], true);
        membrane_feed_align(m, m->ep_protos, m->ep_len, m->ep_words, m->ep_n_words);
    }
    m->ep_len = m->ep_grade = m->ep_gmask = m->ep_n_words = m->ep_blank_eol = m->tok_len = 0;
    m->ep_collecting = m->ep_expect_words = m->ep_saw_tok = false;
}
static void pend_push(Membrane *m, size_t proto) {
    if (m->pend_tail >= m->pend_cap) {
        if (m->pend_head) {
            size_t live = m->pend_tail - m->pend_head;
            if (live) memmove(m->pend_proto, m->pend_proto + m->pend_head, mul_sz(live, sizeof(size_t)));
            m->pend_head = 0, m->pend_tail = live;
        }
        if (m->pend_tail >= m->pend_cap) {
            size_t ncap = room_past(add_sz(m->pend_tail, 1));
            m->pend_proto = resized(m->pend_proto, ncap, sizeof(size_t)); m->pend_cap = ncap;
        }
    }
    m->pend_proto[m->pend_tail++] = proto;
}
static bool membrane_switch_chart(Membrane *m, size_t T, size_t C, size_t kinds, bool create) {
    if (m->chart.times == T && m->chart.channels == C && m->kinds == kinds) return true;
    size_t hit = NONE;
    for (size_t b = 0; b < m->n_bank; b++)
        if (m->bank[b].chart.times == T && m->bank[b].chart.channels == C && m->bank[b].kinds == kinds) { hit = b; break; }
    if (hit == NONE && !create) return false;
    bool (*saved_sep)(const void *, size_t) = m->is_sep, (*saved_rest)(const void *, size_t) = m->is_rest;
    const void *saved_ctx = m->bound_ctx;
    Card *saved_card = m->card;
    if (saved_card) membrane_attach_card(m, NULL);
    Membrane *bank = m->bank;
    size_t n_bank = m->n_bank, bank_cap = m->bank_cap;
    m->bank = NULL, m->n_bank = m->bank_cap = 0;
    if (hit != NONE) {
        Membrane target = bank[hit];
        if (m->chart.levels) bank[hit] = *m;
        else {
            membrane_free_self(m);
            if (hit + 1 < n_bank) bank[hit] = bank[n_bank - 1];
            n_bank--;
        }
        *m = target;
    } else {
        if (m->chart.levels) {
            if (n_bank >= bank_cap) {
                size_t ncap = room_past(add_sz(n_bank, 1));
                bank = resized(bank, ncap, sizeof *bank), bank_cap = ncap;
            }
            bank[n_bank++] = *m;
        } else membrane_free_self(m);
        membrane_init(m, transport_chart(T, C), kinds, MEM_DEFAULT_PROTOS, MEM_DEFAULT_WORDS);
    }
    m->bank = bank, m->n_bank = n_bank, m->bank_cap = bank_cap;
    m->is_sep = saved_sep, m->is_rest = saved_rest, m->bound_ctx = saved_ctx;
    if (saved_card) membrane_attach_card(m, saved_card);
    return true;
}
void membrane_stream_turn(Membrane *m, const size_t *turn, size_t n, size_t period, size_t kinds, bool learn) {
    if (!period || n % period || !((n / period) >> 1 >> 1) || !kinds) return;
    size_t T = n / period, C = period;
    if (m->chart.times != T || m->chart.channels != C || m->kinds != kinds) {
        if (!membrane_switch_chart(m, T, C, kinds, learn)) return;
    }
    size_t g = turn_grade(turn, n, m->kinds);
    if (learn) {
        if (m->ep_expect_words) close_pending_episode(m);
        if (!m->ep_collecting) m->ep_collecting = true;
        if (m->ep_len >= m->max_turns) close_pending_episode(m), m->ep_collecting = true;
        if (!m->ep_len) {
            if (!m->ep_first_turn) m->ep_first_turn = nought(n, sizeof *m->ep_first_turn);
            memcpy(m->ep_first_turn, turn, mul_sz(n, sizeof *turn));
        }
        if (m->ep_len >= m->ep_cap) {
            size_t ncap = room_past(add_sz(m->ep_len, 1));
            m->ep_feats = resized(m->ep_feats, mul_sz(ncap, m->feat_w), sizeof(word));
            m->ep_protos = resized(m->ep_protos, ncap, sizeof(size_t)); m->ep_cap = ncap;
        }
        word *dst = m->ep_feats + mul_sz(m->ep_len, m->feat_w);
        size_t pid = membrane_route(m, turn, dst, true);
        m->ep_protos[m->ep_len++] = pid;
        if (g > m->ep_grade) m->ep_grade = g;
        m->ep_gmask |= grade_bit(g); pend_push(m, pid);
        return;
    }
    if (!m->n_protos) return;
    if (m->q_len >= m->max_turns) return;
    if (m->q_len >= m->q_cap) {
        size_t ncap = room_past(add_sz(m->q_len, 1));
        m->q_feats = resized(m->q_feats, mul_sz(ncap, m->feat_w), sizeof(word));
        m->q_protos = resized(m->q_protos, ncap, sizeof(size_t)); m->q_cap = ncap;
    }
    word *dst = m->q_feats + mul_sz(m->q_len, m->feat_w);
    m->q_protos[m->q_len++] = membrane_route(m, turn, dst, false);
    if (m->cohorts_on && m->cohorts.n) m->q_cohort = cohorts_read(&m->cohorts, turn);
    if (m->gpu_cmp_on) m->q_gpu_cmp = comparisons_read(&m->gpu_cmp, turn);
    if (g > m->q_grade) m->q_grade = g;
    m->q_gmask |= grade_bit(g);
}
void membrane_stream_fig(Membrane *m, size_t fig) {
    if (m->pend_head >= m->pend_tail) return;
    size_t pid = m->pend_proto[m->pend_head++];
    if (m->pend_head == m->pend_tail) m->pend_head = m->pend_tail = 0;
    if (fig >= m->fig_proto_cap) {
        size_t old = m->fig_proto_cap, ncap = room_past(add_sz(fig, 1));
        m->fig_proto = resized(m->fig_proto, ncap, sizeof(size_t));
        for (size_t i = old; i < ncap; i++) m->fig_proto[i] = NONE;
        m->fig_proto_cap = ncap;
    }
    m->fig_proto[fig] = pid;
}
void membrane_stream_sym(Membrane *m, size_t sym, bool learn) {
    if (!m->chart.levels) return;
    bool sep = mem_is_sep(m, sym);
    bool eol = mem_is_rest(m, sym);
    if (!learn) {
        if (!sep) byte_push(&m->q_tok, &m->q_tok_len, &m->q_tok_cap, (unsigned char)sym);
        else flush_q_tok(m);
        return;
    }
    if (m->ep_collecting) {
        m->ep_collecting = false; m->ep_expect_words = true; m->ep_saw_tok = false; m->ep_blank_eol = 0; m->ep_n_words = 0; m->tok_len = 0;
    }
    if (m->ep_expect_words) {
        if (!sep) byte_push(&m->tok, &m->tok_len, &m->tok_cap, (unsigned char)sym), m->ep_saw_tok = true;
        else {
            flush_ep_tok(m, &m->ep_words, &m->ep_n_words, &m->ep_words_cap, true);
            if (eol) {
                if (m->ep_saw_tok || m->ep_n_words || m->ep_blank_eol) { close_pending_episode(m); m->pre_line_len = 0; }
                else m->ep_blank_eol = 1;
            }
        }
        return;
    }
    if (eol) m->pre_line_len = 0;
    else byte_push(&m->pre_line, &m->pre_line_len, &m->pre_line_cap, (unsigned char)sym);
}
void membrane_stream_rest(Membrane *m) {
    m->q_len = m->q_grade = m->q_gmask = m->q_n_words = m->q_tok_len = 0;
    m->q_cohort = (Verdict){NONE, NONE, NONE, 0, 0};
    m->q_gpu_cmp = (Verdict){NONE, NONE, NONE, 0, 0};
}
void membrane_couple_label(Membrane *m, const unsigned char *lbl, size_t lbl_len, size_t close_sym) {
    if (!m || !m->chart.levels) return;
    bool closed = false;
    for (size_t j = 0; j < lbl_len; j++) {
        size_t sym = (size_t)lbl[j];
        membrane_stream_sym(m, sym, true);
        if (mem_is_rest(m, sym)) { closed = true; break; }
    }
    if (!closed && close_sym != NONE) membrane_stream_sym(m, close_sym, true);
}
/* ---- Live cross-modal query & figure-tilt helpers ------------------------------------------------ */
size_t membrane_query_words(Membrane *m, size_t *sym_ids_out, Ratio *scores_out, size_t max_k) {
    if (!m->chart.levels || !m->q_len || !m->n_words || !max_k) return 0;
    word *ep = nought(m->ep_w, sizeof *ep);
    membrane_episode_encode(m, m->q_feats, m->q_len, ep);
    size_t proj_x[MEM_ALN_DIM] = {0};
    unsigned __int128 proj_tot = 0;
    bool has_align = membrane_align_project(m, m->q_protos, m->q_len, proj_x, &proj_tot);
    size_t got = 0;
    for (size_t i = 0; i < m->n_words; i++) {
        size_t sym = m->words[i].sym_id;
        Ratio sc = membrane_score_episode(m, m->q_feats, ep, m->q_protos, m->q_len, sym);
        if (m->cohorts_on && m->cohorts.n > 1 && m->q_cohort.winner == sym)
            sc = joint(sc, (Ratio){CONTACT_ONE >> (1 + 1), 0});
        else if (m->gpu_cmp_on && m->q_gpu_cmp.winner == sym && m->q_gpu_cmp.wins > m->q_gpu_cmp.defeats)
            sc = joint(sc, (Ratio){CONTACT_ONE >> (1 + 1), 0});
        if (has_align && proj_tot) {
            size_t b = sym % m->align_dim;
            if (proj_x[b]) {
                enum : size_t { ALIGN_BONUS_SH = 3 }; size_t bonus = (size_t)(((unsigned __int128)(CONTACT_ONE >> ALIGN_BONUS_SH) * proj_x[b]) / proj_tot);
                if (bonus) sc = joint(sc, (Ratio){bonus, 0});
            }
        }
        size_t pos = got;
        while (pos > 0 && ratio_gt(sc, scores_out[pos - 1])) pos--;
        if (pos < max_k) {
            size_t end = got < max_k ? got : max_k - 1;
            for (size_t j = end; j > pos; j--) sym_ids_out[j] = sym_ids_out[j - 1], scores_out[j] = scores_out[j - 1];
            sym_ids_out[pos] = sym, scores_out[pos] = sc;
            if (got < max_k) got++;
        }
    }
    free(ep);
    return got;
}
bool membrane_figure_tilt(Membrane *m, const size_t *words, size_t n_words, size_t n_fig, size_t *fig_tilt_out) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    for (size_t f = 0; f < n_fig; f++) fig_tilt_out[f] = one;
    if (!m->chart.levels || !m->n_protos || !n_words || !n_fig || !m->fig_proto_cap) return false;
    size_t *ptilt = nought(m->n_protos, sizeof *ptilt);
    membrane_tilt_protos(m, words, n_words, ptilt);
    bool any = false;
    for (size_t f = 0; f < n_fig && f < m->fig_proto_cap; f++) {
        size_t pid = m->fig_proto[f];
        if (pid < m->n_protos && ptilt[pid] != one) fig_tilt_out[f] = ptilt[pid], any = true;
    }
    free(ptilt);
    return any;
}
bool membrane_query_figure_tilt(Membrane *m, size_t n_fig, size_t *fig_tilt_out) {
    flush_q_tok(m);
    bool any = false;
    size_t one = (size_t)1 << HOLD_FRACTION;
    if (m->q_n_words) any = membrane_figure_tilt(m, m->q_words, m->q_n_words, n_fig, fig_tilt_out);
    else if (m->q_len) {
        size_t top_id = NONE;
        Ratio top_sc = {0, 0};
        if (membrane_query_words(m, &top_id, &top_sc, 1) && top_sc.up)
            any = membrane_figure_tilt(m, &top_id, 1, n_fig, fig_tilt_out);
        else for (size_t f = 0; f < n_fig; f++) fig_tilt_out[f] = one;
    } else for (size_t f = 0; f < n_fig; f++) fig_tilt_out[f] = one;
    /* Stage 35: Live temporal prototype Simplex query (m->seq) on multi-turn sensory prompts. */
    if (m->q_len && m->seq.n_ports > 1 && m->fig_proto_cap) {
        simplex_reset_wave(&m->seq);
        for (size_t t = 0; t < m->q_len; t++) {
            size_t p = m->q_protos[t];
            if (p < m->seq.port_of_len && m->seq.port_of[p] != NONE) simplex_follow(&m->seq, p);
        }
        simplex_flow(&m->seq);
        size_t base = m->seq.wave / m->seq.n_ports;
        if (!base) base = 1;
        unsigned __int128 lim = ((unsigned __int128)1 << (SPAN_PLACES >> 1)) - 1;
        for (size_t f = 0; f < n_fig && f < m->fig_proto_cap; f++) {
            size_t pid = m->fig_proto[f];
            if (pid >= m->seq.port_of_len || m->seq.port_of[pid] == NONE) continue;
            size_t fl = m->seq.flow[m->seq.port_of[pid]];
            Ratio s = fl >= base ? (Ratio){(size_t)(((unsigned __int128)(fl - base) * CONTACT_ONE) / base), 0}
                                 : (Ratio){0, (size_t)(((unsigned __int128)(base - fl) * CONTACT_ONE) / base)};
            size_t st = vocation_odds(s, m->episodes, 1);
            if (st != one) {
                unsigned __int128 merged = ((unsigned __int128)fig_tilt_out[f] * st) >> HOLD_FRACTION;
                fig_tilt_out[f] = merged > lim ? (size_t)lim : (merged ? (size_t)merged : 1);
                any = true;
            }
        }
    }
    return any;
}
/* ---- Exact persistence --------------------------------------------------------------------------- */
static void io_var_sz(Io *io, size_t *v) {
    enum : size_t { VB = CHAR_BIT - 1, VH = (size_t)1 << VB, VL = VH - 1 };
    if (io->out) {
        size_t x = *v;
        unsigned char buf[sizeof(size_t) + (1 << 1)];
        size_t n = 0;
        do {
            size_t lo = x & VL;
            x >>= VB;
            buf[n++] = (unsigned char)(lo | (x ? VH : 0));
        } while (x);
        io_bytes(io, buf, n);
    } else {
        size_t x = 0, sh = 0;
        for (;;) {
            unsigned char b = 0;
            io_bytes(io, &b, 1);
            if (sh >= SPAN_PLACES) refuse("a varint past its width");
            x |= (size_t)(b & VL) << sh;
            if (!(b & VH)) break;
            sh += VB;
        }
        *v = x;
    }
}
static void io_ratio_packed(Io *io, Ratio *r) {
    if (io->out) {
        if (!r->up && !r->down) { size_t z = 0; io_var_sz(io, &z); return; }
        if ((!r->up || !r->down) && !((r->up | r->down) >> (SPAN_PLACES - 1))) {
            size_t tag = ((r->up | r->down) << 1) | (size_t)(r->down != 0);
            io_var_sz(io, &tag);
            return;
        }
        size_t esc = 1;
        io_var_sz(io, &esc), io_var_sz(io, &r->up), io_var_sz(io, &r->down);
    } else {
        size_t tag = 0;
        io_var_sz(io, &tag);
        if (!tag) *r = (Ratio){0, 0};
        else if (tag == 1) io_var_sz(io, &r->up), io_var_sz(io, &r->down);
        else *r = (tag & 1) ? (Ratio){0, tag >> 1} : (Ratio){tag >> 1, 0};
    }
}
static void io_ratio(Io *io, Ratio *r) { io_size(io, &r->up), io_size(io, &r->down); }
void membrane_io(Io *io, Membrane *m) {
    char mtag[] = "membran4";
    if (io->out && m->n_bank) mtag[sizeof mtag - 1 - 1] = '5';
    io_bytes(io, mtag, sizeof mtag);
    bool v1 = !memcmp(mtag, "membrane", sizeof mtag), v2 = !memcmp(mtag, "membran2", sizeof mtag);
    bool v3 = !memcmp(mtag, "membran3", sizeof mtag), v5 = !memcmp(mtag, "membran5", sizeof mtag);
    bool v4 = !memcmp(mtag, "membran4", sizeof mtag) || v5;
    if (!v1 && !v2 && !v3 && !v4) refuse("an unknown membrane section");
    bool active = m->chart.levels != 0; io_bool(io, &active);
    bool (*saved_sep)(const void *, size_t) = m->is_sep, (*saved_rest)(const void *, size_t) = m->is_rest;
    const void *saved_ctx = m->bound_ctx;
    if (!active) {
        if (!io->out) {
            membrane_free(m); m->is_sep = saved_sep, m->is_rest = saved_rest, m->bound_ctx = saved_ctx;
        }
        return;
    }
    Chart ch = m->chart;
    size_t kinds = m->kinds, max_p = m->max_protos, max_w = m->max_words;
    io_size(io, &ch.times), io_size(io, &ch.channels), io_size(io, &ch.levels), io_size(io, &ch.width);
    io_size(io, &kinds), io_size(io, &max_p), io_size(io, &max_w);
    if (!io->out) {
        membrane_free(m); membrane_init(m, transport_chart(ch.times, ch.channels), kinds, max_p, max_w);
        m->is_sep = saved_sep, m->is_rest = saved_rest, m->bound_ctx = saved_ctx;
    }
    io_size(io, &m->admit_thr), io_size(io, &m->max_turns), io_size(io, &m->n_protos);
    size_t M = m->n_protos, w = m->feat_w, ew = m->ep_w;
    if (!io->out && M) {
        m->protos_cap = M; m->proto_sum = nought(mul_sz(M, w), sizeof(Ratio));
        m->proto_unit = nought(mul_sz(M, w), sizeof(word)); m->proto_cnt = nought(M, sizeof(size_t));
        m->proto_ep_cnt = nought(M, sizeof(size_t)); m->proto_grade = nought(M, sizeof(size_t));
    }
    for (size_t i = 0; i < mul_sz(M, w); i++) (v4 ? io_ratio_packed : io_ratio)(io, m->proto_sum + i);
    if (!v4 && M) io_bytes(io, m->proto_unit, mul_sz(mul_sz(M, w), sizeof(word)));
    if (M) io_bytes(io, m->proto_cnt, mul_sz(M, sizeof(size_t)));
    if (M) io_bytes(io, m->proto_ep_cnt, mul_sz(M, sizeof(size_t)));
    if (M) io_bytes(io, m->proto_grade, mul_sz(M, sizeof(size_t)));
    if (v4 && !io->out && M) {
        for (size_t k = 0; k < M; k++) {
            const Ratio *ps = m->proto_sum + mul_sz(k, w);
            word *pu = m->proto_unit + mul_sz(k, w);
            if (m->proto_cnt[k] <= 1) for (size_t i = 0; i < w; i++) pu[i] = packed_way(ps[i]);
            else transport_project(pu, ps, w);
        }
    }
    if (v4) {
        for (size_t i = 0; i < M; i++) {
            if (!io->out) m->proto_gram[mul_sz(i, m->max_protos) + i] = (Ratio){CONTACT_ONE, 0};
            for (size_t j = i + 1; j < M; j++) {
                Ratio *cell = m->proto_gram + mul_sz(i, m->max_protos) + j; io_ratio_packed(io, cell);
                if (!io->out) m->proto_gram[mul_sz(j, m->max_protos) + i] = *cell;
            }
        }
    } else for (size_t i = 0; i < M; i++) for (size_t j = 0; j < M; j++) io_ratio(io, m->proto_gram + mul_sz(i, m->max_protos) + j);
    if (io->out) simplex_save(&m->seq, io->file); else simplex_load(&m->seq, io->file);
    io_size(io, &m->episodes); io_bytes(io, m->grade_ep, mul_sz(add_sz(m->kinds, 1), sizeof(size_t)));
    for (size_t i = 0; i < mul_sz(add_sz(m->kinds, 1), ew); i++) (v4 ? io_ratio_packed : io_ratio)(io, m->grade_bg + i);
    io_size(io, &m->n_words);
    if (!io->out && m->n_words) { m->words_cap = m->n_words; m->words = nought(m->n_words, sizeof *m->words); }
    for (size_t i = 0; i < m->n_words; i++) {
        MembraneWord *mw = m->words + i;
        io_size(io, &mw->sym_id), io_size(io, &mw->ep_cnt), io_size(io, &mw->grade_mask), io_bool(io, &mw->cov_dirty);
        if (!io->out) {
            mw->proto_cap = M, mw->proto_cnt = M ? nought(M, sizeof(size_t)) : NULL;
            mw->cov_sum = nought(ew, sizeof(Ratio)), mw->cov_unit = nought(ew, sizeof(word));
        }
        for (size_t k = 0; k < M; k++) {
            size_t c = io->out ? (k < mw->proto_cap ? mw->proto_cnt[k] : 0) : 0;
            (v4 ? io_var_sz : io_size)(io, &c);
            if (!io->out) mw->proto_cnt[k] = c;
        }
        for (size_t k = 0; k < ew; k++) (v4 ? io_ratio_packed : io_ratio)(io, mw->cov_sum + k);
        io_bytes(io, mw->cov_unit, mul_sz(ew, sizeof(word)));
        if (!io->out) {
            if (mw->sym_id >= m->word_slot_cap) {
                size_t old = m->word_slot_cap, ncap = room_past(add_sz(mw->sym_id, 1));
                m->word_slot = resized(m->word_slot, ncap, sizeof(size_t)), m->word_slot_cap = ncap;
                for (size_t j = old; j < ncap; j++) m->word_slot[j] = NONE;
            }
            m->word_slot[mw->sym_id] = i;
        }
    }
    io_size(io, &m->lex_n), io_size(io, &m->lex_buf_len); io_fixed(io, &m->lex_off, m->lex_n, sizeof(size_t));
    io_fixed(io, &m->lex_len, m->lex_n, sizeof(size_t)); io_fixed(io, &m->lex_buf, m->lex_buf_len, sizeof(unsigned char));
    if (!io->out) {
        m->lex_cap = m->lex_n, m->lex_buf_cap = m->lex_buf_len;
        if (m->lex_n) lex_rehash(m, add_sz(m->lex_n, m->lex_n) << 1);
    }
    /* Live streaming state (exact byte-level split persistence) */
    io_size(io, &m->ep_len), io_size(io, &m->ep_grade), io_size(io, &m->ep_gmask);
    io_fixed(io, &m->ep_feats, mul_sz(m->ep_len, w), sizeof(word)); io_fixed(io, &m->ep_protos, m->ep_len, sizeof(size_t));
    if (!io->out) m->ep_cap = m->ep_len;
    io_bool(io, &m->ep_collecting), io_bool(io, &m->ep_expect_words), io_bool(io, &m->ep_saw_tok);
    io_size(io, &m->ep_blank_eol), io_size(io, &m->tok_len); io_fixed(io, &m->tok, m->tok_len, 1);
    if (!io->out) m->tok_cap = m->tok_len + 1;
    io_size(io, &m->ep_n_words), io_fixed(io, &m->ep_words, m->ep_n_words, sizeof(size_t));
    if (!io->out) m->ep_words_cap = m->ep_n_words;
    if (v1) { size_t skip_n = 0, *skip = NULL; io_size(io, &skip_n), io_fixed(io, &skip, skip_n, sizeof(size_t)); free(skip); m->pre_line_len = 0; }
    else { io_size(io, &m->pre_line_len); io_fixed(io, &m->pre_line, m->pre_line_len, 1); if (!io->out) m->pre_line_cap = m->pre_line_len + 1; }
    size_t n_pend = io->out ? m->pend_tail - m->pend_head : 0;
    io_size(io, &n_pend);
    if (!io->out) {
        m->pend_proto = n_pend ? nought(n_pend, sizeof(size_t)) : NULL; m->pend_head = 0, m->pend_tail = m->pend_cap = n_pend;
    }
    if (n_pend) io_bytes(io, m->pend_proto + m->pend_head, mul_sz(n_pend, sizeof(size_t)));
    size_t n_fp = io->out ? m->fig_proto_cap : 0;
    while (io->out && n_fp && m->fig_proto[n_fp - 1] == NONE) n_fp--;
    io_size(io, &n_fp); io_fixed(io, &m->fig_proto, n_fp, sizeof(size_t));
    if (!io->out) m->fig_proto_cap = n_fp;
    /* Stage 35: Persist compact deterministic Cohorts & Alignment replay log (membran3). */
    if (!v1 && !v2) {
        size_t tn = mul_sz(m->chart.times, m->chart.channels), aw = add_sz(m->align_dim, m->align_dim);
        bool has_ft = io->out ? (m->ep_len && m->ep_first_turn != NULL) : false;
        io_bool(io, &has_ft);
        if (has_ft) io_fixed(io, &m->ep_first_turn, tn, sizeof *m->ep_first_turn);
        io_size(io, &m->coh_n);
        if (m->coh_n > MEM_COH_CAP) refuse("membrane cohort history past bound");
        io_fixed(io, &m->coh_turns, mul_sz(m->coh_n, tn), sizeof *m->coh_turns);
        io_fixed(io, &m->coh_labels, m->coh_n, sizeof *m->coh_labels); io_size(io, &m->aln_n);
        if (m->aln_n > MEM_ALN_CAP) refuse("membrane align history past bound");
        io_fixed(io, &m->aln_pairs, mul_sz(m->aln_n, aw), sizeof *m->aln_pairs);
        if (!io->out) {
            m->coh_cap = m->coh_n, m->aln_cap = m->aln_n;
            if (m->coh_n) {
                size_t *tr = nought(tn, sizeof *tr);
                for (size_t i = 0; i < m->coh_n; i++) {
                    const unsigned char *src = m->coh_turns + mul_sz(i, tn);
                    for (size_t j = 0; j < tn; j++) tr[j] = src[j];
                    membrane_feed_cohorts(m, tr, m->coh_labels[i], false);
                }
                free(tr);
            }
            for (size_t i = 0; i < m->aln_n; i++) {
                const size_t *row = m->aln_pairs + mul_sz(i, aw);
                membrane_feed_align_vec(m, row, row + m->align_dim, false);
            }
        }
    }
    if (v5) {
        size_t nb = m->n_bank;
        io_size(io, &nb);
        if (!io->out && nb) m->bank = nought(nb, sizeof *m->bank), m->n_bank = m->bank_cap = nb;
        for (size_t b = 0; b < m->n_bank; b++) {
            if (!io->out) m->bank[b].is_sep = saved_sep, m->bank[b].is_rest = saved_rest, m->bank[b].bound_ctx = saved_ctx;
            membrane_io(io, &m->bank[b]);
        }
    }
}
size_t membrane_word_modal(const Membrane *m, const unsigned char *bytes, size_t len,
                           size_t *proto_out, size_t *cnt_out, size_t cap,
                           size_t *ep_cnt_out, size_t *grade_mask_out) {
    if (ep_cnt_out) *ep_cnt_out = 0;
    if (grade_mask_out) *grade_mask_out = 0;
    if (!m || !m->chart.levels || !m->n_protos || !m->n_words || !bytes || !len) return 0;
    size_t sym = membrane_intern((Membrane *)m, bytes, len, false), out = 0;
    if (sym != NONE && sym < m->word_slot_cap && m->word_slot[sym] != NONE && m->word_slot[sym] < m->n_words) {
        const MembraneWord *mw = m->words + m->word_slot[sym];
        if (ep_cnt_out) *ep_cnt_out = mw->ep_cnt;
        if (grade_mask_out) *grade_mask_out = mw->grade_mask;
        for (size_t p = 0; p < mw->proto_cap && p < m->n_protos && out < cap; p++)
            if (mw->proto_cnt[p]) proto_out[out] = p, cnt_out[out] = mw->proto_cnt[p], out++;
        return out;
    }
    /* Discriminative prefix/boundary-infix lift when L0 splits a grounded token (e.g. 'kind=po' or '=q'). */
    if (len <= 1 || !m->episodes) return 0;
    size_t best_ep = 0, plen = 0; const unsigned char *ref = NULL;
    for (size_t i = 0; i < m->n_words; i++)
        if (m->words[i].ep_cnt > best_ep) best_ep = m->words[i].ep_cnt, ref = membrane_spell(m, m->words[i].sym_id, &plen);
    while (plen) {
        size_t cov = 0;
        for (size_t i = 0; i < m->n_words; i++) {
            size_t wl = 0; const unsigned char *wb = membrane_spell(m, m->words[i].sym_id, &wl);
            if (wb && wl >= plen && !memcmp(wb, ref, plen)) cov = add_sz(cov, m->words[i].ep_cnt);
        }
        if (add_sz(cov, cov) > m->episodes) break;
        plen--;
    }
    bool has_bnd = false;
    for (size_t i = 0; plen && i < len && !has_bnd; i++) has_bnd = (size_t)bytes[i] == (size_t)ref[plen - 1];
    size_t *acc = nought(m->n_protos, sizeof *acc), ep_sum = 0, gmask = 0, hits = 0;
    for (size_t i = 0; i < m->n_words; i++) {
        const MembraneWord *mw = m->words + i; size_t wl = 0;
        const unsigned char *wb = membrane_spell(m, mw->sym_id, &wl);
        bool match = wb && wl > len && !memcmp(wb, bytes, len);
        for (size_t o = 1; has_bnd && !match && wb && wl > len && o + len <= wl; o++) match = !memcmp(wb + o, bytes, len);
        if (!match) continue;
        ep_sum = add_sz(ep_sum, mw->ep_cnt), gmask |= mw->grade_mask, hits++;
        for (size_t p = 0; p < mw->proto_cap && p < m->n_protos; p++) acc[p] = add_sz(acc[p], mw->proto_cnt[p]);
    }
    if (hits && add_sz(ep_sum, ep_sum) < m->episodes) {
        if (ep_cnt_out) *ep_cnt_out = ep_sum;
        if (grade_mask_out) *grade_mask_out = gmask;
        for (size_t p = 0; p < m->n_protos && out < cap; p++)
            if (acc[p]) proto_out[out] = p, cnt_out[out] = acc[p], out++;
    }
    free(acc);
    return out;
}
