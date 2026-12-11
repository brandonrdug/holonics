/* hold.card.c: the hold's growth on the card, plain C23 for both media (hold.h). Every count, square, test and score the fission
 * takes over a length's stretches runs here, a lane a stretch's entry, a symbol or a stretch, while the processor makes the few
 * choices between them (hold.c). Every sum is of whole numbers, so the order the lanes add in changes nothing. */
#include "card/kernel.h"
#include "hold/hold.h"

#define ADD(p, v) __atomic_fetch_add((p), (v), __ATOMIC_RELAXED)

static size_t *word_at(size_t a) { return (size_t *)a; }
static bool *flag_at(size_t a) { return (bool *)a; }

/* The first length, one unit a stretch: its symbol, once. */
KERNEL hold_first(HoldOps o) {
    size_t t = thread_index();
    if (t >= o.n_rows) return;
    word_at(o.sym2)[t] = word_at(o.seq)[t], word_at(o.cnt2)[t] = 1, word_at(o.len2)[t] = 1;
}

/* A stretch of the next length: its two halves' symbols merged in order, a symbol in both counted once with both counts. */
KERNEL hold_merge(HoldOps o) {
    size_t i = thread_index();
    if (i >= o.n_rows) return;
    const size_t *sym = word_at(o.sym), *cnt = word_at(o.cnt), *len = word_at(o.len);
    size_t a = (i << 1) * o.cap, b = a + o.cap, la = len[i << 1], lb = len[(i << 1) + 1], x = 0, y = 0, m = 0, out = (i << 1) * o.cap;
    size_t *s2 = word_at(o.sym2) + out, *c2 = word_at(o.cnt2) + out;
    while (x < la && y < lb) {
        size_t u = sym[a + x], v = sym[b + y];
        if (u < v) s2[m] = u, c2[m++] = cnt[a + x++];
        else if (v < u) s2[m] = v, c2[m++] = cnt[b + y++];
        else s2[m] = u, c2[m++] = hold_sum(cnt[a + x++], cnt[b + y++], "a stretch's count");
    }
    for (; x < la; x++) s2[m] = sym[a + x], c2[m++] = cnt[a + x];
    for (; y < lb; y++) s2[m] = sym[b + y], c2[m++] = cnt[b + y];
    word_at(o.len2)[i] = m;
    __atomic_fetch_max(&word_at(o.red)[HOLD_WIDTH], m, __ATOMIC_RELAXED);
}

/* Each of the node's stretches' symbols counted (on one side, when sided), and their squared counts when asked. */
KERNEL hold_tally(HoldOps o) {
    size_t l = thread_index();
    if (l >= o.lanes) return;
    size_t r = l / o.width, j = l % o.width, row = word_at(o.rows)[r];
    if (j >= word_at(o.len)[row] || (o.sided && flag_at(o.side)[r] != (bool)o.want)) return;
    size_t slot = row * o.cap + j, a = word_at(o.sym)[slot], c = word_at(o.cnt)[slot];
    ADD(&word_at(o.into)[a], c);
    if (o.squares) ADD(&word_at(o.sq)[a], hold_product(c, c, "a square"));
}

/* How much each symbol's count varies from stretch to stretch, in it: the most, then the first symbol that holds it. */
static size_t spread(const HoldOps *o, size_t a) {
    size_t na = word_at(o->n)[a];
    return hold_product(o->n_rows, word_at(o->sq)[a], "a spread") - hold_product(na, na, "a spread");
}

KERNEL hold_spread(HoldOps o) {
    size_t j = thread_index();
    if (j >= o.n_sy) return;
    size_t a = word_at(o.sy)[j];
    if (word_at(o.n)[a]) __atomic_fetch_max(&word_at(o.red)[HOLD_SPREAD], spread(&o, a), __ATOMIC_RELAXED);
}

KERNEL hold_seed(HoldOps o) {
    size_t j = thread_index();
    if (j >= o.n_sy) return;
    size_t a = word_at(o.sy)[j];
    if (word_at(o.n)[a] && spread(&o, a) == word_at(o.red)[HOLD_SPREAD]) __atomic_fetch_min(&word_at(o.red)[HOLD_SEED], a, __ATOMIC_RELAXED);
}

/* The first sides: a stretch goes left where it holds the seed more than the node does on average. */
KERNEL hold_seed_side(HoldOps o) {
    size_t r = thread_index();
    if (r >= o.n_rows) return;
    size_t row = word_at(o.rows)[r], lo = 0, hi = word_at(o.len)[row], c = 0;
    const size_t *sym = word_at(o.sym) + row * o.cap;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (sym[mid] < o.k) lo = mid + 1;
        else hi = mid;
    }
    if (lo < word_at(o.len)[row] && sym[lo] == o.k) c = word_at(o.cnt)[row * o.cap + lo];
    flag_at(o.side)[r] = hold_product(c, o.n_rows, "a seed") > o.n_k;
}

/* Each symbol's two sides: whether it pays for a share of its own on each, by Pearson's statistic of its 2 x 2 table passing the
 * places of the node's count; the paying symbols' counts summed, for the rest's share. */
KERNEL hold_pay(HoldOps o) {
    size_t j = thread_index();
    if (j >= o.n_sy) return;
    size_t a = word_at(o.sy)[j], na = word_at(o.n)[a], l = word_at(o.nl)[a];
    word_at(o.nr)[a] = na - l, flag_at(o.pay)[a] = false;
    if (!na || na >= o.N) return;
    size_t p = hold_product(l, o.NR, "a symbol's table"), q = hold_product(na - l, o.NL, "a symbol's table"), det = p > q ? p - q : q - p;
    if (!det) return;
    size_t lhs = hold_sum(hold_lg(o.N), hold_sum(hold_lg(det), hold_lg(det), "a statistic"), "a statistic");
    size_t rhs = hold_sum(hold_sum(hold_lg(na), hold_lg(o.N - na), "a statistic"), hold_sum(hold_lg(o.NL), hold_lg(o.NR), "a statistic"),
                          "a statistic");
    if (lhs <= hold_sum(rhs, o.at_places, "a statistic")) return;
    flag_at(o.pay)[a] = true;
    size_t *red = word_at(o.red);
    ADD(&red[HOLD_PAY], (size_t)1), ADD(&red[HOLD_PN], na), ADD(&red[HOLD_PNL], l), ADD(&red[HOLD_PNR], na - l);
}

/* Each symbol's log ratio on each side: a paying symbol its side's share (one count spread by the node's shares) over the node's;
 * every other, the rest's. */
KERNEL hold_tilt(HoldOps o) {
    size_t j = thread_index();
    if (j >= o.n_sy) return;
    size_t a = word_at(o.sy)[j], na = word_at(o.n)[a];
    Ratio *wl = (Ratio *)o.wl, *wr = (Ratio *)o.wr;
    if (flag_at(o.pay)[a]) {
        wl[a] = hold_ratio_of(hold_sum(hold_product(word_at(o.nl)[a], o.N, "a side's share"), na, "a side's share"),
                              hold_product(o.NL + 1, na, "a side's share"));
        wr[a] = hold_ratio_of(hold_sum(hold_product(word_at(o.nr)[a], o.N, "a side's share"), na, "a side's share"),
                              hold_product(o.NR + 1, na, "a side's share"));
    } else wl[a] = (Ratio){o.rest_l_up, o.rest_l_down}, wr[a] = (Ratio){o.rest_r_up, o.rest_r_down};
}

/* Each stretch's two scores: its symbols' log ratios on each side, each as many times as the stretch holds it. */
KERNEL hold_score(HoldOps o) {
    size_t l = thread_index();
    if (l >= o.lanes) return;
    size_t r = l / o.width, j = l % o.width, row = word_at(o.rows)[r];
    if (j >= word_at(o.len)[row]) return;
    size_t slot = row * o.cap + j, a = word_at(o.sym)[slot], c = word_at(o.cnt)[slot];
    Ratio wl = ((const Ratio *)o.wl)[a], wr = ((const Ratio *)o.wr)[a];
    size_t *scl = word_at(o.scl) + (r << 1), *scr = word_at(o.scr) + (r << 1);
    ADD(&scl[0], hold_product(c, wl.up, "a score")), ADD(&scl[1], hold_product(c, wl.down, "a score"));
    ADD(&scr[0], hold_product(c, wr.up, "a score")), ADD(&scr[1], hold_product(c, wr.down, "a score"));
}

KERNEL hold_unscore(HoldOps o) {
    size_t r = thread_index();
    if (r >= o.n_rows) return;
    size_t *scl = word_at(o.scl) + (r << 1), *scr = word_at(o.scr) + (r << 1);
    scl[0] = scl[1] = scr[0] = scr[1] = 0;
}

/* The node's symbols nought again: their left counts before a side is counted; everything, before the classes below. */
KERNEL hold_zero(HoldOps o) {
    size_t j = thread_index();
    if (j >= o.n_sy) return;
    size_t a = word_at(o.sy)[j];
    word_at(o.nl)[a] = 0;
    if (o.zero_all) word_at(o.n)[a] = word_at(o.nr)[a] = word_at(o.sq)[a] = 0, flag_at(o.pay)[a] = false;
}

/* The node's symbols' side counts and whether each pays, in the order of its symbols, for the processor's split. */
KERNEL hold_gather(HoldOps o) {
    size_t j = thread_index();
    if (j >= o.n_sy) return;
    size_t a = word_at(o.sy)[j];
    word_at(o.g_nl)[j] = word_at(o.nl)[a], word_at(o.g_nr)[j] = word_at(o.nr)[a], flag_at(o.g_pay)[j] = flag_at(o.pay)[a];
}

#ifndef __NVPTX__
CARD_RUN(hold_first, HoldOps)
CARD_RUN(hold_merge, HoldOps)
CARD_RUN(hold_tally, HoldOps)
CARD_RUN(hold_spread, HoldOps)
CARD_RUN(hold_seed, HoldOps)
CARD_RUN(hold_seed_side, HoldOps)
CARD_RUN(hold_pay, HoldOps)
CARD_RUN(hold_tilt, HoldOps)
CARD_RUN(hold_score, HoldOps)
CARD_RUN(hold_unscore, HoldOps)
CARD_RUN(hold_zero, HoldOps)
CARD_RUN(hold_gather, HoldOps)
const CardLane hold_lanes[] = {
    {"hold_first", hold_first_lane},   {"hold_merge", hold_merge_lane},       {"hold_tally", hold_tally_lane},
    {"hold_spread", hold_spread_lane}, {"hold_seed", hold_seed_lane},         {"hold_seed_side", hold_seed_side_lane},
    {"hold_pay", hold_pay_lane},       {"hold_tilt", hold_tilt_lane},         {"hold_score", hold_score_lane},
    {"hold_unscore", hold_unscore_lane}, {"hold_zero", hold_zero_lane},       {"hold_gather", hold_gather_lane},
    {NULL, NULL},
};
#endif
