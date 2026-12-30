/* shape_law.c: Unified ShapeLaw discovery/evaluation (multi-digit linear/inv, mul/div/mod,
 * Cayley/Actions/MoveMap, nested Dyck/register/def DAGs, deduplicated BitPlaneLaw) and
 * evidence-calibrated cut_SR-aware wave fusion.
 * Zero floats, zero signed types, zero fixed-width words, zero bare literals > 1, zero unary dials. */
#include "holarchy/shape_internal.h"

static _Atomic size_t sh_bp_uid, sh_tmpl_uid;

static size_t bp_eval_nib(size_t op, size_t a, size_t b) {
    if (!op) return (a + b) & SH_BP_NIB_MASK;
    if (op == 1) return (a + SH_BP_NIB_ST - b) & SH_BP_NIB_MASK;
    if (op == SH_TWO) return (b + SH_BP_NIB_ST - a) & SH_BP_NIB_MASK;
    return (a ^ b) & SH_BP_NIB_MASK;
}
static size_t bp_lane_val(const Block *blk, size_t lane) {
    size_t v = 0, w = blk->w < SPAN_PLACES ? blk->w : SPAN_PLACES;
    for (size_t k = w; k--;) v = (v << 1) | ((size_t)(blk->plane[k] >> lane) & 1);
    return v;
}
static void bp_flush_one(Block *dst, size_t *acc) {
    size_t max_v = 0;
    for (size_t l = 0; l < SPAN_PLACES; l++) if (acc[l] > max_v) max_v = acc[l];
    if (!max_v) return;
    size_t w = hold_places(max_v);
    span planes[SPAN_PLACES];
    for (size_t p = 0; p < w; p++) planes[p] = 0;
    for (size_t l = 0; l < SPAN_PLACES; l++) {
        size_t v = acc[l]; if (!v) continue;
        span bit = (span)1 << l;
        for (size_t p = 0; v; p++, v >>= 1) if (v & 1) planes[p] |= bit;
        acc[l] = 0;
    }
    Block delta = {.plane = planes, .w = w, .cap = w}, sum = {0};
    block_add(&sum, dst, &delta), block_free(dst), *dst = sum;
}
void sh_bp_flush_packed(size_t bp_fast_ne[SPAN_PLACES][CHAR_BIT], size_t bp_fast_nib[SH_TWO][SPAN_PLACES],
                        size_t *bp_fast_cnt, size_t bp_pack_ne[SPAN_PLACES], size_t *bp_pack_cnt,
                        size_t bp_pack_nib[SH_TWO][SH_NIB_PAIRS], size_t bp_pack_x[CHAR_BIT][SH_FOUR],
                        size_t *bp_x_pack_cnt, size_t bp_x_eq_acc[CHAR_BIT][SPAN_PLACES],
                        size_t bp_x_ne_acc[CHAR_BIT][SPAN_PLACES], bool to_acc,
                        size_t bp_eq_acc[CHAR_BIT][SPAN_PLACES], size_t bp_ne_acc[CHAR_BIT][SPAN_PLACES],
                        size_t bp_nib_hit_acc[SH_TWO][SPAN_PLACES], size_t bp_nib_miss_acc[SH_TWO][SPAN_PLACES],
                        size_t dst_fast_ne[SPAN_PLACES][CHAR_BIT], size_t dst_fast_nib[SH_TWO][SPAN_PLACES],
                        size_t *dst_fast_cnt) {
    size_t m_all = SH_BYTE - 1;
    if (*bp_pack_cnt) {
        for (size_t l = 0; l < SH_BIT_LANES; l++) {
            size_t w = bp_pack_ne[l]; bp_pack_ne[l] = 0;
            for (size_t k = 0; k < CHAR_BIT; k++) dst_fast_ne[l][k] += (w >> (k * CHAR_BIT)) & m_all;
        }
        for (size_t nh = 0; nh < SH_TWO; nh++) for (size_t pr = 0, nl = 0; pr < SH_NIB_PAIRS; pr++) {
            size_t w = bp_pack_nib[nh][pr]; bp_pack_nib[nh][pr] = 0;
            for (size_t op = 0; op < SH_BP_NIB_TOT; op++, nl++) dst_fast_nib[nh][nl] += (w >> (op * CHAR_BIT)) & m_all;
        }
        *bp_pack_cnt = 0;
    }
    if (*bp_x_pack_cnt) {
        size_t xc = *bp_x_pack_cnt; *bp_x_pack_cnt = 0;
        for (size_t k = 0; k < CHAR_BIT; k++) for (size_t d = 0, xl = 0; d < SH_FOUR; d++) {
            size_t w = bp_pack_x[k][d]; bp_pack_x[k][d] = 0;
            for (size_t jb = 0; jb < CHAR_BIT; jb++, xl++) {
                size_t ne = (w >> (jb * CHAR_BIT)) & m_all;
                bp_x_ne_acc[k][xl] += ne, bp_x_eq_acc[k][xl] += xc - ne;
            }
        }
    }
    if (to_acc && *bp_fast_cnt) {
        size_t cnt = *bp_fast_cnt; *bp_fast_cnt = 0;
        for (size_t l = 0; l < SH_BIT_LANES; l++) for (size_t k = 0; k < CHAR_BIT; k++) {
            size_t ne = bp_fast_ne[l][k]; bp_fast_ne[l][k] = 0;
            bp_ne_acc[k][l] += ne, bp_eq_acc[k][l] += cnt - ne;
        }
        for (size_t nh = 0; nh < SH_TWO; nh++) for (size_t nl = 0; nl < SH_NIB_LANES; nl++) {
            size_t hv = bp_fast_nib[nh][nl]; bp_fast_nib[nh][nl] = 0;
            bp_nib_hit_acc[nh][nl] += hv, bp_nib_miss_acc[nh][nl] += cnt - hv;
        }
    } else if (!to_acc && *bp_fast_cnt && dst_fast_cnt && dst_fast_ne != bp_fast_ne) {
        for (size_t l = 0; l < SH_BIT_LANES; l++) for (size_t k = 0; k < CHAR_BIT; k++)
            dst_fast_ne[l][k] += bp_fast_ne[l][k], bp_fast_ne[l][k] = 0;
        for (size_t nh = 0; nh < SH_TWO; nh++) for (size_t nl = 0; nl < SH_NIB_LANES; nl++)
            dst_fast_nib[nh][nl] += bp_fast_nib[nh][nl], bp_fast_nib[nh][nl] = 0;
        *dst_fast_cnt += *bp_fast_cnt, *bp_fast_cnt = 0;
    }
}
void sh_bp_free_blocks(ShapeBody *b) {
    for (size_t k = 0; k < CHAR_BIT; k++)
        block_free(&b->bp_eq[k]), block_free(&b->bp_ne[k]), block_free(&b->bp_x_eq[k]), block_free(&b->bp_x_ne[k]);
    for (size_t nh = 0; nh < SH_TWO; nh++) block_free(&b->bp_nib_hit[nh]), block_free(&b->bp_nib_miss[nh]);
    memset(b->bp_eq_acc, 0, sizeof b->bp_eq_acc), memset(b->bp_ne_acc, 0, sizeof b->bp_ne_acc);
    memset(b->bp_x_eq_acc, 0, sizeof b->bp_x_eq_acc), memset(b->bp_x_ne_acc, 0, sizeof b->bp_x_ne_acc);
    memset(b->bp_nib_hit_acc, 0, sizeof b->bp_nib_hit_acc), memset(b->bp_nib_miss_acc, 0, sizeof b->bp_nib_miss_acc);
    memset(b->bp_fast_ne, 0, sizeof b->bp_fast_ne), memset(b->bp_fast_nib, 0, sizeof b->bp_fast_nib);
    memset(b->bp_pack_ne, 0, sizeof b->bp_pack_ne), memset(b->bp_pack_nib, 0, sizeof b->bp_pack_nib);
    memset(b->bp_pack_x, 0, sizeof b->bp_pack_x), memset(b->bp_rule, 0, sizeof b->bp_rule);
    memset(b->bp_x_rule, 0, sizeof b->bp_x_rule), memset(b->bp_nib_rule, 0, sizeof b->bp_nib_rule);
    memset(b->bp_bit_one, 0, sizeof b->bp_bit_one);
    b->bp_fast_cnt = b->bp_pack_cnt = b->bp_x_pack_cnt = b->bp_seen = b->bp_n_rules = b->bp_last_weigh = 0;
    b->bp_dirty = b->bp_acc_dirty = false, b->bp_weigh_gen = ++sh_bp_uid;
}
void sh_bp_flush(ShapeBody *b) {
    if (!b || !b->bp_acc_dirty) return;
    sh_bp_flush_packed(b->bp_fast_ne, b->bp_fast_nib, &b->bp_fast_cnt, b->bp_pack_ne, &b->bp_pack_cnt,
                       b->bp_pack_nib, b->bp_pack_x, &b->bp_x_pack_cnt, b->bp_x_eq_acc, b->bp_x_ne_acc,
                       true, b->bp_eq_acc, b->bp_ne_acc, b->bp_nib_hit_acc, b->bp_nib_miss_acc,
                       b->bp_fast_ne, b->bp_fast_nib, &b->bp_fast_cnt);
    for (size_t k = 0; k < CHAR_BIT; k++) {
        bp_flush_one(&b->bp_eq[k], b->bp_eq_acc[k]), bp_flush_one(&b->bp_ne[k], b->bp_ne_acc[k]);
        bp_flush_one(&b->bp_x_eq[k], b->bp_x_eq_acc[k]), bp_flush_one(&b->bp_x_ne[k], b->bp_x_ne_acc[k]);
    }
    for (size_t nh = 0; nh < SH_TWO; nh++)
        bp_flush_one(&b->bp_nib_hit[nh], b->bp_nib_hit_acc[nh]), bp_flush_one(&b->bp_nib_miss[nh], b->bp_nib_miss_acc[nh]);
    b->bp_acc_dirty = false;
}
void sh_bp_observe_into(const ShapeBody *b, ShapePlace *pl, size_t sym, bool learn, bool want_x,
                        size_t bp_eq_acc[CHAR_BIT][SPAN_PLACES], size_t bp_ne_acc[CHAR_BIT][SPAN_PLACES],
                        size_t bp_x_eq_acc[CHAR_BIT][SPAN_PLACES], size_t bp_x_ne_acc[CHAR_BIT][SPAN_PLACES],
                        size_t bp_nib_hit_acc[SH_TWO][SPAN_PLACES], size_t bp_nib_miss_acc[SH_TWO][SPAN_PLACES],
                        size_t bp_fast_ne[SPAN_PLACES][CHAR_BIT], size_t bp_fast_nib[SH_TWO][SPAN_PLACES],
                        size_t *bp_fast_cnt, size_t bp_pack_ne[SPAN_PLACES], size_t *bp_pack_cnt,
                        size_t bp_pack_nib[SH_TWO][SH_NIB_PAIRS], size_t bp_pack_x[CHAR_BIT][SH_FOUR],
                        size_t *bp_x_pack_cnt, size_t bp_bit_one[CHAR_BIT], size_t *bp_seen, bool *bp_dirty) {
    if (sym >= SH_BYTE) { pl->bp_len = 0; return; }
    if (learn && pl->bp_len >= SH_TWO) {
        const unsigned char *rg = pl->bp_ring;
        size_t m_all = SH_BYTE - 1;
        if (pl->bp_len == SH_BP_HIST) {
            size_t rv[SH_BP_HIST], lane = 0, y0 = sym & SH_BP_NIB_MASK, y1 = (sym >> SH_BP_NIB) & SH_BP_NIB_MASK;
            for (size_t d = 0; d < SH_BP_HIST; d++) rv[d] = (size_t)rg[d];
            const size_t *tbl = b->bp_bit_tbl;
            for (size_t d2 = SH_TWO; d2 <= SH_BP_HIST; d2++) for (size_t d1 = 1; d1 < d2; d1++, lane++)
                bp_pack_ne[lane] += tbl[sym ^ rv[d2 - 1] ^ rv[d1 - 1]];
            for (size_t d = 1; d <= SH_BP_HIST; d++, lane++) bp_pack_ne[lane] += tbl[sym ^ rv[d - 1]];
            for (size_t d2 = SH_TWO, pr = 0; d2 <= SH_BP_NIB; d2++) {
                size_t c0 = rv[d2 - 1] & SH_BP_NIB_MASK, c1 = (rv[d2 - 1] >> SH_BP_NIB) & SH_BP_NIB_MASK;
                for (size_t d1 = 1; d1 < d2; d1++, pr++) {
                    size_t a0 = rv[d1 - 1] & SH_BP_NIB_MASK, a1 = (rv[d1 - 1] >> SH_BP_NIB) & SH_BP_NIB_MASK;
                    size_t s0 = (a0 + c0) & SH_BP_NIB_MASK, s1 = (a1 + c1) & SH_BP_NIB_MASK;
                    size_t d0 = (a0 + SH_BP_NIB_ST - c0) & SH_BP_NIB_MASK, d1v = (a1 + SH_BP_NIB_ST - c1) & SH_BP_NIB_MASK;
                    size_t r0 = (c0 + SH_BP_NIB_ST - a0) & SH_BP_NIB_MASK, r1v = (c1 + SH_BP_NIB_ST - a1) & SH_BP_NIB_MASK;
                    size_t x0 = a0 ^ c0, x1 = a1 ^ c1;
                    bp_pack_nib[0][pr] += (s0 == y0 ? (size_t)1 : 0) | ((d0 == y0 ? (size_t)1 : 0) << CHAR_BIT)
                        | ((r0 == y0 ? (size_t)1 : 0) << (CHAR_BIT << 1)) | ((x0 == y0 ? (size_t)1 : 0) << (CHAR_BIT * SH_THREE))
                        | ((s1 == y0 ? (size_t)1 : 0) << (CHAR_BIT << SH_TWO)) | ((x1 == y0 ? (size_t)1 : 0) << (CHAR_BIT * SH_FIVE));
                    bp_pack_nib[1][pr] += (s1 == y1 ? (size_t)1 : 0) | ((d1v == y1 ? (size_t)1 : 0) << CHAR_BIT)
                        | ((r1v == y1 ? (size_t)1 : 0) << (CHAR_BIT << 1)) | ((x1 == y1 ? (size_t)1 : 0) << (CHAR_BIT * SH_THREE))
                        | ((s0 == y1 ? (size_t)1 : 0) << (CHAR_BIT << SH_TWO)) | ((x0 == y1 ? (size_t)1 : 0) << (CHAR_BIT * SH_FIVE));
                }
            }
            size_t z0 = 0, z1 = 0;
            if (++(*bp_pack_cnt) == m_all)
                sh_bp_flush_packed(bp_fast_ne, bp_fast_nib, bp_fast_cnt, bp_pack_ne, bp_pack_cnt,
                                   bp_pack_nib, bp_pack_x, &z0, bp_x_eq_acc, bp_x_ne_acc,
                                   false, bp_eq_acc, bp_ne_acc, bp_nib_hit_acc, bp_nib_miss_acc,
                                   bp_fast_ne, bp_fast_nib, NULL);
            if (want_x) {
                for (size_t d = 0; d < SH_FOUR; d++) {
                    size_t w0 = tbl[rv[d]], w1 = tbl[rv[d] ^ m_all];
                    for (size_t k = 0; k < CHAR_BIT; k++) bp_pack_x[k][d] += ((sym >> k) & 1) ? w1 : w0;
                }
                if (++(*bp_x_pack_cnt) == m_all)
                    sh_bp_flush_packed(bp_fast_ne, bp_fast_nib, &z0, bp_pack_ne, &z1,
                                       bp_pack_nib, bp_pack_x, bp_x_pack_cnt, bp_x_eq_acc, bp_x_ne_acc,
                                       false, bp_eq_acc, bp_ne_acc, bp_nib_hit_acc, bp_nib_miss_acc,
                                       bp_fast_ne, bp_fast_nib, NULL);
            }
            (*bp_fast_cnt)++;
        } else {
            size_t plen = pl->bp_len, lane = 0;
            for (size_t d2 = SH_TWO; d2 <= SH_BP_HIST; d2++) {
                if (d2 > plen) { lane += d2 - 1; continue; }
                size_t r2 = sym ^ (size_t)rg[d2 - 1];
                for (size_t d1 = 1; d1 < d2; d1++, lane++)
                    for (size_t diff = r2 ^ (size_t)rg[d1 - 1], k = 0; k < CHAR_BIT; k++) {
                        size_t bit = (diff >> k) & 1; bp_ne_acc[k][lane] += bit, bp_eq_acc[k][lane] += bit ^ 1;
                    }
            }
            for (size_t d = 1; d <= SH_BP_HIST; d++, lane++) if (d <= plen)
                for (size_t diff = sym ^ (size_t)rg[d - 1], k = 0; k < CHAR_BIT; k++) {
                    size_t bit = (diff >> k) & 1; bp_ne_acc[k][lane] += bit, bp_eq_acc[k][lane] += bit ^ 1;
                }
            for (size_t nh = 0; nh < SH_TWO; nh++) {
                size_t sh = nh ? SH_BP_NIB : 0, csh = nh ? 0 : SH_BP_NIB, yn = (sym >> sh) & SH_BP_NIB_MASK, nl = 0;
                for (size_t d2 = SH_TWO; d2 <= SH_BP_NIB; d2++) {
                    if (d2 > plen) { nl += (d2 - 1) * SH_BP_NIB_TOT; continue; }
                    size_t c = ((size_t)rg[d2 - 1] >> sh) & SH_BP_NIB_MASK, xc = ((size_t)rg[d2 - 1] >> csh) & SH_BP_NIB_MASK;
                    for (size_t d1 = 1; d1 < d2; d1++) {
                        size_t a = ((size_t)rg[d1 - 1] >> sh) & SH_BP_NIB_MASK, xa = ((size_t)rg[d1 - 1] >> csh) & SH_BP_NIB_MASK;
                        size_t ops[SH_BP_NIB_TOT] = {
                            ((a + c) & SH_BP_NIB_MASK) == yn ? 1 : 0, ((a + SH_BP_NIB_ST - c) & SH_BP_NIB_MASK) == yn ? 1 : 0,
                            ((c + SH_BP_NIB_ST - a) & SH_BP_NIB_MASK) == yn ? 1 : 0, (a ^ c) == yn ? 1 : 0,
                            ((xa + xc) & SH_BP_NIB_MASK) == yn ? 1 : 0, (xa ^ xc) == yn ? 1 : 0
                        };
                        for (size_t q = 0; q < SH_BP_NIB_TOT; q++, nl++)
                            bp_nib_hit_acc[nh][nl] += ops[q], bp_nib_miss_acc[nh][nl] += ops[q] ^ 1;
                    }
                }
            }
            if (want_x) {
                size_t dlim = plen < SH_FOUR ? plen : SH_FOUR;
                for (size_t k = 0; k < CHAR_BIT; k++) for (size_t d = 1, xl = 0, yk = (sym >> k) & 1; d <= dlim; d++)
                    for (size_t jb = 0, rb = (size_t)rg[d - 1]; jb < CHAR_BIT; jb++, xl++) {
                        size_t diff = ((rb >> jb) & 1) ^ yk; bp_x_ne_acc[k][xl] += diff, bp_x_eq_acc[k][xl] += diff ^ 1;
                    }
            }
        }
        for (size_t k = 0; k < CHAR_BIT; k++) bp_bit_one[k] += (sym >> k) & 1;
        (*bp_seen)++, *bp_dirty = true;
    }
    for (size_t i = SH_BP_HIST - 1; i > 0; i--) pl->bp_ring[i] = pl->bp_ring[i - 1];
    pl->bp_ring[0] = (unsigned char)sym;
    if (pl->bp_len < SH_BP_HIST) pl->bp_len++;
}
static bool bp_binary_mode(const ShapeBody *b) { return b->binary_skip || b->any_lane_binary; }
static bool bp_better(size_t hv, size_t mv, size_t bh, size_t bm) { return (FieldWide)hv * (bm + 1) > (FieldWide)bh * (mv + 1); }
static bool bp_bit_osc(const ShapeBody *b, size_t k) {
    size_t o = b->bp_bit_one[k], z = b->bp_seen >= o ? b->bp_seen - o : 0;
    return o >= SH_EIGHT && z >= SH_EIGHT;
}
static size_t bp_bin_ent_q16(size_t a, size_t c) {
    size_t tot = a + c; if (!tot) return 0;
    size_t lt = hold_lg(tot);
    FieldWide s = (a ? (FieldWide)a * (lt - hold_lg(a)) : 0) + (c ? (FieldWide)c * (lt - hold_lg(c)) : 0);
    return (size_t)(s / tot);
}
static bool bp_beats_marg(const ShapeBody *b, size_t k, size_t hv, size_t mv, size_t tv) {
    size_t o = b->bp_bit_one[k], z = b->bp_seen >= o ? b->bp_seen - o : 0, mk = o < z ? o : z;
    if (!bp_binary_mode(b))
        return hv * SH_SIXTEEN >= tv * (SH_SIXTEEN - 1) && (FieldWide)(mv << SH_TWO) * b->bp_seen < (FieldWide)mk * tv;
    if (!tv || (FieldWide)mv * b->bp_seen >= (FieldWide)mk * tv) return false;
    size_t hm = bp_bin_ent_q16(o, z), hc = bp_bin_ent_q16(hv, mv);
    return hm > hc && (FieldWide)tv * (hm - hc) > (FieldWide)(CHAR_BIT << 1) << HOLD_FRACTION;
}
void sh_bp_weigh(ShapeEngine *se) {
    ShapeBody *b = se->body; size_t n_act = 0; sh_bp_flush(b);
    for (size_t k = 0; k < CHAR_BIT; k++) {
        b->bp_rule[k] = (BpBitRule){0}, b->bp_x_rule[k] = (BpXRule){0};
        if (!bp_bit_osc(b, k)) continue;
        span below = 0, same = 0, above = 0; Block tot = {0};
        block_order(&below, &same, &above, &b->bp_eq[k], &b->bp_ne[k]), block_add(&tot, &b->bp_eq[k], &b->bp_ne[k]);
        size_t lane = 0, bh = 0, bm = 0;
        for (size_t d2 = SH_TWO; d2 <= SH_BP_HIST; d2++) for (size_t d1 = 1; d1 < d2; d1++, lane++) {
            span m = (span)1 << lane; if (!(above & m) && !(below & m)) continue;
            bool inv = (below & m) != 0; size_t tv = bp_lane_val(&tot, lane); if (tv < SH_BP_MIN_TOT) continue;
            size_t hv = bp_lane_val(inv ? &b->bp_ne[k] : &b->bp_eq[k], lane), mv = tv - hv;
            if (bp_beats_marg(b, k, hv, mv, tv) && (!b->bp_rule[k].active || bp_better(hv, mv, bh, bm)))
                b->bp_rule[k] = (BpBitRule){true, inv, d1, d2, hv, mv}, bh = hv, bm = mv;
        }
        for (size_t d = 1; d <= SH_BP_HIST; d++, lane++) {
            if (!bp_binary_mode(b) && b->n_seen <= (SH_BYTE >> 1)) continue;
            span m = (span)1 << lane; if (!(above & m) && !(below & m)) continue;
            bool inv = (below & m) != 0; size_t tv = bp_lane_val(&tot, lane); if (tv < SH_BP_MIN_TOT) continue;
            size_t hv = bp_lane_val(inv ? &b->bp_ne[k] : &b->bp_eq[k], lane), mv = tv - hv;
            if (bp_beats_marg(b, k, hv, mv, tv) && (!b->bp_rule[k].active || bp_better(hv, mv, bh, bm)))
                b->bp_rule[k] = (BpBitRule){true, inv, d, 0, hv, mv}, bh = hv, bm = mv;
        }
        block_free(&tot);
        if (bp_binary_mode(b)) {
            span xb = 0, xs = 0, xa = 0; Block xt = {0}; size_t xl = 0, xbh = 0, xbm = 0;
            block_order(&xb, &xs, &xa, &b->bp_x_eq[k], &b->bp_x_ne[k]), block_add(&xt, &b->bp_x_eq[k], &b->bp_x_ne[k]);
            for (size_t d = 1; d <= SH_FOUR; d++) for (size_t jb = 0; jb < CHAR_BIT; jb++, xl++) {
                span m = (span)1 << xl; if (!(xa & m) && !(xb & m)) continue;
                bool inv = (xb & m) != 0; size_t tv = bp_lane_val(&xt, xl); if (tv < SH_BP_MIN_TOT) continue;
                size_t hv = bp_lane_val(inv ? &b->bp_x_ne[k] : &b->bp_x_eq[k], xl), mv = tv - hv;
                if (bp_beats_marg(b, k, hv, mv, tv) && (!b->bp_x_rule[k].active || bp_better(hv, mv, xbh, xbm)))
                    b->bp_x_rule[k] = (BpXRule){true, inv, d, jb, hv, mv}, xbh = hv, xbm = mv;
            }
            block_free(&xt);
            if (b->bp_x_rule[k].active && (!b->bp_rule[k].active || bp_better(xbh, xbm, bh, bm))) b->bp_rule[k].active = false;
            else b->bp_x_rule[k].active = false;
        }
        if (b->bp_rule[k].active || b->bp_x_rule[k].active) n_act++;
    }
    for (size_t nh = 0; nh < SH_TWO; nh++) {
        b->bp_nib_rule[nh] = (BpNibRule){0}; size_t sh = nh ? SH_BP_NIB : 0, osc = 0;
        for (size_t q = 0; q < SH_BP_NIB; q++) if (bp_bit_osc(b, sh + q)) osc++;
        if (osc < SH_TWO) continue;
        span below = 0, same = 0, above = 0; Block tot = {0};
        block_order(&below, &same, &above, &b->bp_nib_hit[nh], &b->bp_nib_miss[nh]);
        block_add(&tot, &b->bp_nib_hit[nh], &b->bp_nib_miss[nh]);
        size_t lane = 0, bh = 0, bm = 0;
        for (size_t d2 = SH_TWO; d2 <= SH_BP_NIB; d2++) for (size_t d1 = 1; d1 < d2; d1++)
            for (size_t op = 0; op < SH_BP_NIB_TOT; op++, lane++) {
                if (!(above & ((span)1 << lane))) continue;
                size_t tv = bp_lane_val(&tot, lane); if (tv < SH_BP_MIN_TOT) continue;
                size_t hv = bp_lane_val(&b->bp_nib_hit[nh], lane), mv = tv - hv;
                bool cross = op >= SH_BP_NIB_OPS;
                size_t rop = cross ? (op == SH_BP_NIB_OPS ? 0 : SH_THREE) : op;
                if (hv * SH_SIXTEEN >= tv * (SH_SIXTEEN - 1) && (!b->bp_nib_rule[nh].active || bp_better(hv, mv, bh, bm)))
                    b->bp_nib_rule[nh] = (BpNibRule){true, cross, rop, d1, d2, hv, mv}, bh = hv, bm = mv;
            }
        block_free(&tot);
        if (b->bp_nib_rule[nh].active) n_act++;
    }
    b->bp_n_rules = n_act, b->bp_dirty = false, b->bp_weigh_gen = ++sh_bp_uid;
    if (n_act) se->settled = true;
}
static size_t bp_scale_pmi(size_t val, size_t mv, size_t hv, size_t mp, size_t mo) {
    FieldWide num = (FieldWide)(mv + 1) * (mp + 1), den = (FieldWide)(hv + 1) * (mo + 1);
    if (num >= den) return val;
    size_t out = (size_t)(((FieldWide)val * num) / den);
    return out ? out : 1;
}
static bool bp_fill_tilt(size_t *tilt, size_t n_sym, size_t top, size_t val_bit, size_t mask_bit,
                         const size_t bh[CHAR_BIT], const size_t bm[CHAR_BIT], const size_t b_mp[CHAR_BIT],
                         const size_t b_mo[CHAR_BIT], const BpNibRule nr[SH_TWO], const bool nact[SH_TWO],
                         const size_t nm[SH_TWO], const size_t nv[SH_TWO]) {
    size_t ak[CHAR_BIT], n_ak = 0, tbl[SH_BYTE], n_tbl = 1, tbl_nh[SH_FOUR][SH_BYTE];
    tbl[0] = top;
    for (size_t k = 0; k < CHAR_BIT; k++) {
        if (!(mask_bit & ((size_t)1 << k))) continue;
        ak[n_ak++] = k;
        for (size_t s = 0; s < n_tbl; s++) tbl[n_tbl + s] = bp_scale_pmi(tbl[s], bm[k], bh[k], b_mp[k], b_mo[k]);
        n_tbl <<= 1;
    }
    bool need_nh = nact[0] || nact[1];
    if (need_nh) for (size_t s = 0; s < n_tbl; s++) {
        size_t v0 = tbl[s], v1 = nact[0] ? bp_scale_pmi(v0, nr[0].miss, nr[0].hit, 0, 0) : v0;
        size_t v2 = nact[1] ? bp_scale_pmi(v0, nr[1].miss, nr[1].hit, 0, 0) : v0;
        tbl_nh[0][s] = v0, tbl_nh[1][s] = v1, tbl_nh[SH_TWO][s] = v2;
        tbl_nh[SH_THREE][s] = (nact[0] && nact[1]) ? bp_scale_pmi(v1, nr[1].miss, nr[1].hit, 0, 0) : (nact[0] ? v1 : v2);
    }
    size_t lim = n_sym < SH_BYTE ? n_sym : SH_BYTE, lo = top, hi = 0;
    for (size_t x = 0; x < n_sym; x++) {
        size_t v = top;
        if (x < lim) {
            size_t d = x ^ val_bit, idx = 0;
            for (size_t q = 0; q < n_ak; q++) idx |= ((d >> ak[q]) & 1) << q;
            if (!need_nh) v = tbl[idx];
            else {
                size_t nb = ((nact[0] && (x & nm[0]) != nv[0]) ? (size_t)1 : 0) | ((nact[1] && (x & nm[1]) != nv[1]) ? SH_TWO : 0);
                v = tbl_nh[nb][idx];
            }
        }
        tilt[x] = v; if (v < lo) lo = v; if (v > hi) hi = v;
    }
    return lo < hi;
}
bool sh_bp_predict_tilt(const ShapeEngine *se, size_t place_id, size_t *tilt, size_t n_sym) {
    const ShapeBody *b = se->body;
    if (!b || !b->bp_n_rules || place_id >= b->n_place) return false;
    const ShapePlace *pl = &b->place[place_id];
    if (pl->bp_len < SH_TWO || n_sym < SH_TWO) return false;
    size_t top = (size_t)1 << HOLD_FRACTION << HOLD_FRACTION, mask_bit = 0, val_bit = 0;
    size_t bh[CHAR_BIT] = {0}, bm[CHAR_BIT] = {0}, b_mp[CHAR_BIT] = {0}, b_mo[CHAR_BIT] = {0}, nm[SH_TWO] = {0}, nv[SH_TWO] = {0};
    bool any = false, full = pl->bp_len == SH_BP_HIST, nact[SH_TWO] = {false, false};
    for (size_t k = 0; k < CHAR_BIT; k++) {
        const BpBitRule *r = &b->bp_rule[k]; const BpXRule *xr = &b->bp_x_rule[k];
        size_t o = b->bp_bit_one[k], z = b->bp_seen >= o ? b->bp_seen - o : 0, p = 0, hv = 0, mv = 0; bool ok = false;
        if (r->active && (full || (r->d1 <= pl->bp_len && (!r->d2 || r->d2 <= pl->bp_len)))) {
            p = ((size_t)pl->bp_ring[r->d1 - 1] >> k) & 1;
            if (r->d2) p ^= ((size_t)pl->bp_ring[r->d2 - 1] >> k) & 1;
            if (r->inv) p ^= 1;
            hv = r->hit, mv = r->miss, ok = true;
        } else if (xr->active && (full || xr->d <= pl->bp_len)) {
            p = ((size_t)pl->bp_ring[xr->d - 1] >> xr->j) & 1;
            if (xr->inv) p ^= 1;
            hv = xr->hit, mv = xr->miss, ok = true;
        }
        if (ok) { mask_bit |= (size_t)1 << k; if (p) val_bit |= (size_t)1 << k; bh[k] = hv, bm[k] = mv, b_mp[k] = p ? o : z, b_mo[k] = p ? z : o, any = true; }
    }
    for (size_t nh = 0; nh < SH_TWO; nh++) {
        const BpNibRule *nr = &b->bp_nib_rule[nh];
        if (!nr->active || (!full && nr->d2 > pl->bp_len)) continue;
        size_t sh = nr->cross ? (nh ? 0 : SH_BP_NIB) : (nh ? SH_BP_NIB : 0);
        size_t a = ((size_t)pl->bp_ring[nr->d1 - 1] >> sh) & SH_BP_NIB_MASK, c = ((size_t)pl->bp_ring[nr->d2 - 1] >> sh) & SH_BP_NIB_MASK;
        nm[nh] = (size_t)SH_BP_NIB_MASK << (nh ? SH_BP_NIB : 0), nv[nh] = bp_eval_nib(nr->op, a, c) << (nh ? SH_BP_NIB : 0), nact[nh] = any = true;
    }
    if (!any) return false;
    return !tilt || bp_fill_tilt(tilt, n_sym, top, val_bit, mask_bit, bh, bm, b_mp, b_mo, b->bp_nib_rule, nact, nm, nv);
}

/* ---- MoveMap positional permutations -------------------------------------------------------- */
static bool add_or_verify_move(ShapeBody *b, const size_t *sel, size_t sel_len, size_t width, const size_t *pi, size_t sup) {
    for (size_t i = 0; i < b->n_moves; i++) {
        MoveMap *m = &b->moves[i];
        if (m->width == width && sh_span_eq(m->sel, m->sel_len, sel, sel_len)) {
            if (!memcmp(m->pi, pi, width * sizeof *pi)) return m->support += sup, true;
            return false;
        }
    }
    b->moves = room_for(b->moves, &b->moves_cap, b->n_moves + 1, sizeof *b->moves);
    b->moves[b->n_moves++] = (MoveMap){sh_dup_words(sel, sel_len), sel_len, width, sh_dup_words(pi, width), sup};
    return true;
}
static const MoveMap *find_move(const ShapeBody *b, const size_t *sel, size_t sel_len, size_t width) {
    for (size_t i = 0; i < b->n_moves; i++)
        if (b->moves[i].width == width && sh_span_eq(b->moves[i].sel, b->moves[i].sel_len, sel, sel_len)) return &b->moves[i];
    return NULL;
}
static void push_perm(ShSchema *sc, size_t kind, size_t out_s, size_t in_s, size_t s1, size_t s2, size_t w, bool split) {
    sc->perm = room_for(sc->perm, &sc->perm_cap, sc->n_perm + 1, sizeof *sc->perm);
    sc->perm[sc->n_perm++] = (PermLaw){kind, out_s, in_s, s1, s2, w, split}, sc->has_law = true;
}
void sh_discover_moves_single(ShapeBody *b, ShSchema *sc, bool multi_byte) {
    if (sc->n_rec < SH_MIN_SUP) return;
    for (size_t out_s = 1; out_s < sc->n_toks; out_s++) {
        if (!sh_slot_is_fixed_var(sc, out_s, SH_TWO)) continue;
        bool already = false;
        for (size_t p = 0; p < sc->n_perm && !already; p++) already = sc->perm[p].out_s == out_s;
        if (already) continue;
        size_t L = sc->slot[out_s].min_len;
        for (size_t in_s = 0; in_s < out_s; in_s++) {
            if (!sh_slot_is_fixed_var(sc, in_s, L) || sc->slot[in_s].min_len != L) continue;
            bool is_perm = true;
            for (size_t r = 0; r < sc->n_rec && is_perm; r++) {
                const ShRec *rc = &sc->rec[r]; const size_t *op = rc->bytes + rc->tok[out_s].off, *ip = rc->bytes + rc->tok[in_s].off;
                size_t osum = 0, isum = 0, ox = 0, ix = 0;
                for (size_t q = 0; q < L; q++) osum += op[q], isum += ip[q], ox ^= op[q], ix ^= ip[q];
                is_perm = (osum == isum && ox == ix);
            }
            if (!is_perm) continue;
            for (size_t sel_s = 0; sel_s < out_s; sel_s++) {
                if (sel_s == in_s || sc->slot[sel_s].is_const || !sc->slot[sel_s].max_len) continue;
                if ((!multi_byte && sc->slot[sel_s].max_len > 1) || (multi_byte && sc->slot[sel_s].max_len == 1)) continue;
                size_t **sels = NULL, *sellens = NULL, ns = 0, scap = 0, ok_sels = 0; bool imp = false;
                for (size_t r = 0; r < sc->n_rec && !imp; r++) {
                    const ShRec *rc = &sc->rec[r]; const size_t *sp = rc->bytes + rc->tok[sel_s].off; size_t sl = rc->tok[sel_s].len; bool found = false;
                    for (size_t k = 0; k < ns && !found; k++) found = sh_span_eq(sels[k], sellens[k], sp, sl);
                    if (!found) {
                        if ((ns + 1) * SH_MIN_SUP > sc->n_rec) { imp = true; break; }
                        sels = room_for(sels, &scap, ns + 1, sizeof *sels), sellens = resized(sellens, scap, sizeof *sellens);
                        sels[ns] = sh_dup_words(sp, sl), sellens[ns++] = sl;
                    }
                }
                if (!imp) for (size_t k = 0; k < ns; k++) {
                    size_t *pi = nought(L, sizeof *pi), cnt = 0; bool valid = true;
                    for (size_t pos = 0; pos < L && valid; pos++) {
                        bool pinned = false, amb = false;
                        for (size_t src = 0; src < L; src++) {
                            bool all_eq = true; size_t seen_r = 0;
                            for (size_t r = 0; r < sc->n_rec; r++) {
                                const ShRec *rc = &sc->rec[r];
                                if (!sh_span_eq(rc->bytes + rc->tok[sel_s].off, rc->tok[sel_s].len, sels[k], sellens[k])) continue;
                                seen_r++;
                                if (rc->bytes[rc->tok[out_s].off + pos] != rc->bytes[rc->tok[in_s].off + src]) { all_eq = false; break; }
                            }
                            if (seen_r && all_eq) { if (pinned) amb = true; else pi[pos] = src, pinned = true; }
                        }
                        if (!pinned || amb) valid = false;
                    }
                    if (valid) {
                        for (size_t r = 0; r < sc->n_rec; r++)
                            if (sh_span_eq(sc->rec[r].bytes + sc->rec[r].tok[sel_s].off, sc->rec[r].tok[sel_s].len, sels[k], sellens[k])) cnt++;
                        if (cnt >= SH_MIN_SUP && add_or_verify_move(b, sels[k], sellens[k], L, pi, cnt)) ok_sels++;
                    }
                    free(pi);
                }
                for (size_t k = 0; k < ns; k++) free(sels[k]);
                free(sels), free(sellens);
                if (!imp && ok_sels && ok_sels == ns) { push_perm(sc, PERM_SINGLE, out_s, in_s, sel_s, NONE, L, false); break; }
            }
        }
    }
}
void sh_discover_moves_composed(ShapeBody *b, ShSchema *sc) {
    if (!b->n_moves || sc->n_rec < SH_MIN_SUP) return;
    for (size_t out_s = 1; out_s < sc->n_toks; out_s++) {
        if (!sh_slot_is_fixed_var(sc, out_s, SH_TWO)) continue;
        bool already = false;
        for (size_t p = 0; p < sc->n_perm && !already; p++) already = sc->perm[p].out_s == out_s;
        if (already) continue;
        size_t L = sc->slot[out_s].min_len;
        for (size_t in_s = 0; in_s < out_s && !already; in_s++) {
            if (!sh_slot_is_fixed_var(sc, in_s, L) || sc->slot[in_s].min_len != L) continue;
            for (size_t sel_s = 0; sel_s < out_s && !already; sel_s++) {
                if (sel_s == in_s || sc->slot[sel_s].is_const) continue;
                bool ok = true;
                for (size_t r = 0; r < sc->n_rec && ok; r++) {
                    const ShRec *rc = &sc->rec[r]; const MoveMap *mv = find_move(b, rc->bytes + rc->tok[sel_s].off, rc->tok[sel_s].len, L);
                    if (!mv) { ok = false; break; }
                    for (size_t pos = 0; pos < L && ok; pos++) ok = rc->bytes[rc->tok[out_s].off + pos] == rc->bytes[rc->tok[in_s].off + mv->pi[pos]];
                }
                if (ok) push_perm(sc, PERM_SINGLE, out_s, in_s, sel_s, NONE, L, false), already = true;
            }
            for (size_t s1 = 0; s1 < out_s && !already; s1++) {
                if (s1 == in_s || sc->slot[s1].is_const) continue;
                for (size_t s2 = s1 + 1; s2 < out_s && !already; s2++) {
                    if (s2 == in_s || sc->slot[s2].is_const) continue;
                    for (size_t dir = 0; dir < SH_TWO && !already; dir++) {
                        bool ok = true;
                        for (size_t r = 0; r < sc->n_rec && ok; r++) {
                            const ShRec *rc = &sc->rec[r];
                            const MoveMap *m1 = find_move(b, rc->bytes + rc->tok[s1].off, rc->tok[s1].len, L);
                            const MoveMap *m2 = find_move(b, rc->bytes + rc->tok[s2].off, rc->tok[s2].len, L);
                            if (!m1 || !m2) { ok = false; break; }
                            for (size_t pos = 0; pos < L && ok; pos++)
                                ok = rc->bytes[rc->tok[out_s].off + pos] == rc->bytes[rc->tok[in_s].off + (!dir ? m1->pi[m2->pi[pos]] : m2->pi[m1->pi[pos]])];
                        }
                        if (ok) push_perm(sc, !dir ? PERM_COMP_LR : PERM_COMP_RL, out_s, in_s, s1, s2, L, false), already = true;
                    }
                }
                if (!already && sc->slot[s1].min_len == SH_TWO && sc->slot[s1].max_len == SH_TWO) {
                    for (size_t half = 0; half < SH_TWO && !already; half++) {
                        bool ok = true;
                        for (size_t r = 0; r < sc->n_rec && ok; r++) {
                            const ShRec *rc = &sc->rec[r]; const MoveMap *mv = find_move(b, rc->bytes + rc->tok[s1].off + half, 1, L);
                            if (!mv) { ok = false; break; }
                            for (size_t pos = 0; pos < L && ok; pos++) ok = rc->bytes[rc->tok[out_s].off + pos] == rc->bytes[rc->tok[in_s].off + mv->pi[pos]];
                        }
                        if (ok) push_perm(sc, !half ? PERM_SPLIT_FIRST : PERM_SPLIT_SECOND, out_s, in_s, s1, NONE, L, true), already = true;
                    }
                    for (size_t dir = 0; dir < SH_TWO && !already; dir++) {
                        bool ok = true;
                        for (size_t r = 0; r < sc->n_rec && ok; r++) {
                            const ShRec *rc = &sc->rec[r]; const size_t *selp = rc->bytes + rc->tok[s1].off;
                            const MoveMap *m1 = find_move(b, selp, 1, L), *m2 = find_move(b, selp + 1, 1, L);
                            if (!m1 || !m2) { ok = false; break; }
                            for (size_t pos = 0; pos < L && ok; pos++)
                                ok = rc->bytes[rc->tok[out_s].off + pos] == rc->bytes[rc->tok[in_s].off + (!dir ? m1->pi[m2->pi[pos]] : m2->pi[m1->pi[pos]])];
                        }
                        if (ok) push_perm(sc, !dir ? PERM_COMP_LR : PERM_COMP_RL, out_s, in_s, s1, NONE, L, true), already = true;
                    }
                }
            }
        }
    }
}

/* ---- Single-op / composed / trace ALU & Actions/Relation laws ------------------------------- */
size_t sh_eval_single_op(const ShapeBody *b, size_t op_id, size_t va, size_t vb) {
    if (op_id == NONE || op_id >= b->n_ops) return NONE;
    const CodecOpMap *op = &b->ops[op_id]; const AlphaChart *ac = &b->alpha[op->alpha_id]; size_t R = ac->alpha_len;
    if (va >= R || vb >= R) return NONE;
    switch (op->kind) {
    case ALU_ADD: return sh_bp_add_mod(va, vb, R);
    case ALU_SUB: return sh_bp_sub_mod(va, vb, R);
    case ALU_MUL: return (size_t)(((FieldWide)va * vb) % R);
    case ALU_DIV: return (vb && !(va % vb)) ? va / vb : NONE;
    case ALU_MOD: return vb ? va % vb : NONE;
    case ALU_XOR: return sh_bp_xor(va, vb);
    case ALU_AFFINE:
        if (op->rel_ok) { size_t y[SH_THREE] = {1, va, vb}, out[1] = {0}; if (relation_ports(&op->rel, y, NULL, out) && out[0] < R) return out[0]; }
        return NONE;
    case ALU_ACTION:
        if (op->act_ok) {
            size_t x[SH_TWO] = {ac->sym_to_idx[ac->inv[va]], ac->sym_to_idx[ac->inv[vb]]};
            ActionReading rd = actions_read((Actions *)&op->act, x, NONE);
            if (rd.state != NONE && rd.state < R) return ac->val[rd.state];
        }
        return NONE;
    default: return NONE;
    }
}
size_t sh_eval_comp_op(const ShapeBody *b, size_t kind, size_t op1, size_t op2, size_t va, size_t vb) {
    size_t z = sh_eval_single_op(b, op1, va, vb);
    if (z == NONE) return NONE;
    if (kind == ALU_COMP_ZB) return sh_eval_single_op(b, op2, z, vb);
    if (kind == ALU_COMP_ZA) return sh_eval_single_op(b, op2, z, va);
    if (kind == ALU_COMP_AZ) return sh_eval_single_op(b, op2, va, z);
    if (kind == ALU_COMP_BZ) return sh_eval_single_op(b, op2, vb, z);
    return NONE;
}
size_t sh_eval_any_op(const ShapeBody *b, size_t op_id, size_t va, size_t vb) {
    if (op_id == NONE || op_id >= b->n_ops) return NONE;
    const CodecOpMap *op = &b->ops[op_id];
    return (op->kind >= ALU_COMP_ZB && op->kind <= ALU_COMP_BZ)
        ? sh_eval_comp_op(b, op->kind, op->comp1, op->comp2, va, vb) : sh_eval_single_op(b, op_id, va, vb);
}
size_t sh_find_op_by_name(const ShapeBody *b, const size_t *name, size_t nlen) {
    for (size_t i = 0; i < b->n_ops; i++)
        if (b->ops[i].kind != ALU_NONE && sh_span_eq(b->ops[i].op_name, b->ops[i].op_len, name, nlen)) return i;
    return NONE;
}
static size_t find_kv_before(const ShSchema *sc, const size_t *key, size_t klen, size_t before) {
    for (size_t t = before; t-- > 0;)
        if (sc->slot[t].is_keyval && sh_span_eq(sc->slot[t].key, sc->slot[t].key_len, key, klen)) return t;
    return NONE;
}
void sh_discover_alu_single(ShapeEngine *se, ShSchema *sc) {
    ShapeBody *b = se->body; size_t nt = sc->n_toks, K = se->kinds;
    if (sc->n_rec < SH_MIN_SUP) return;
    size_t out_s = NONE, a_s = NONE, b_s = NONE, op_s = NONE;
    for (size_t t = nt; t-- > 0;)
        if (sc->slot[t].is_keyval && sh_slot_is_fixed_var(sc, t, 1) && sc->slot[t].max_len == 1) {
            if (out_s == NONE) out_s = t; else if (b_s == NONE) b_s = t; else if (a_s == NONE) a_s = t;
        }
    if (out_s == NONE || a_s == NONE || b_s == NONE) return;
    for (size_t t = b_s + 1; t < out_s; t++) if (!sc->slot[t].is_const && !sc->slot[t].is_keyval) { op_s = t; break; }
    if (op_s == NONE) for (size_t t = b_s + 1; t < out_s; t++) if (!sc->slot[t].is_keyval) { op_s = t; break; }
    if (op_s == NONE) return;
    bool *seen = nought(K, sizeof *seen); size_t R = 0;
    for (size_t r = 0; r < sc->n_rec; r++) {
        const ShRec *rc = &sc->rec[r];
        size_t cs[SH_THREE] = {rc->bytes[rc->tok[a_s].off], rc->bytes[rc->tok[b_s].off], rc->bytes[rc->tok[out_s].off]};
        for (size_t q = 0; q < SH_THREE; q++) if (cs[q] < K && !seen[cs[q]]) seen[cs[q]] = true, R++;
    }
    if (R < SH_TWO || R > SH_BYTE) { free(seen); return; }
    size_t *asym = nought(R, sizeof *asym), *s2i = nought(K, sizeof *s2i), ai = 0;
    for (size_t s = 0; s < K; s++) s2i[s] = NONE;
    for (size_t s = 0; s < K; s++) if (seen[s]) s2i[s] = ai, asym[ai++] = s;
    free(seen);
    size_t **oname = NULL, *olen = NULL, **tbl = NULL, no = 0, ocap = 0;
    for (size_t r = 0; r < sc->n_rec; r++) {
        const ShRec *rc = &sc->rec[r]; const size_t *nm = rc->bytes + rc->tok[op_s].off; size_t nl = rc->tok[op_s].len, oi = NONE;
        for (size_t k = 0; k < no && oi == NONE; k++) if (sh_span_eq(oname[k], olen[k], nm, nl)) oi = k;
        if (oi == NONE) {
            oname = room_for(oname, &ocap, no + 1, sizeof *oname), olen = resized(olen, ocap, sizeof *olen), tbl = resized(tbl, ocap, sizeof *tbl);
            oname[no] = sh_dup_words(nm, nl), olen[no] = nl, tbl[no] = nought(R * R, sizeof *tbl[no]);
            for (size_t q = 0; q < R * R; q++) tbl[no][q] = NONE;
            oi = no++;
        }
        size_t ia = s2i[rc->bytes[rc->tok[a_s].off]], ib = s2i[rc->bytes[rc->tok[b_s].off]], ic = s2i[rc->bytes[rc->tok[out_s].off]];
        if (tbl[oi][ia * R + ib] == NONE) tbl[oi][ia * R + ib] = ic;
        else if (tbl[oi][ia * R + ib] != ic) tbl[oi][ia * R + ib] = NONE;
    }
    size_t *best_val = nought(R, sizeof *best_val), *cand_val = nought(R, sizeof *cand_val), best_id = NONE, best_score = 0;
    bool have_ring = false, have_xor = false;
    for (size_t oi = 0; oi < no; oi++) {
        size_t e = sh_table_identity(tbl[oi], R); if (e == NONE) continue;
        for (size_t g = 0; g < R; g++) {
            if (g == e || !sh_try_cyclic_chart(tbl[oi], R, e, g, cand_val)) continue;
            size_t score = 1;
            for (size_t oj = 0; oj < no; oj++) if (oj != oi) {
                if (sh_verify_xor_chart(tbl[oj], R, cand_val) >= SH_MIN_SUP) score += R;
                if (sh_verify_sub_chart(tbl[oj], R, cand_val) >= SH_MIN_SUP) score += SH_TWO;
            }
            if (!have_ring || score > best_score) memcpy(best_val, cand_val, R * sizeof *best_val), have_ring = true, best_id = e, best_score = score;
            if (no > 1 && score >= 1 + R) break;
        }
        if (have_ring && best_score == 1 && no > 1) {
            size_t *bv = sh_dup_words(best_val, R);
            for (size_t k = 1; k < R; k++) {
                if (smith_gcd(k, R) != 1) continue;
                for (size_t x = 0; x < R; x++) cand_val[x] = (bv[x] * k) % R;
                size_t score = 1;
                for (size_t oj = 0; oj < no; oj++) if (oj != oi) {
                    if (sh_verify_xor_chart(tbl[oj], R, cand_val) >= SH_MIN_SUP) score += R;
                    if (sh_verify_sub_chart(tbl[oj], R, cand_val) >= SH_MIN_SUP) score += SH_TWO;
                }
                if (score > best_score) memcpy(best_val, cand_val, R * sizeof *best_val), best_score = score;
            }
            free(bv);
        }
    }
    if (!have_ring) for (size_t oi = 0; oi < no && !have_xor; oi++) {
        size_t e = sh_table_identity(tbl[oi], R);
        if (e != NONE && sh_try_xor_only_chart(tbl[oi], R, e, best_val)) have_xor = true, best_id = e;
    }
    free(cand_val);
    if (!have_ring && !have_xor) {
        for (size_t x = 0; x < R; x++) best_val[x] = x;
        for (size_t oi = 0; oi < no && best_id == NONE; oi++) best_id = sh_table_identity(tbl[oi], R);
    }
    b->alpha = room_for(b->alpha, &b->alpha_cap, b->n_alpha + 1, sizeof *b->alpha);
    size_t aid = b->n_alpha++, any_op = 0; AlphaChart *ac = &b->alpha[aid];
    *ac = (AlphaChart){.alpha_len = R, .sym = asym, .val = best_val, .inv = nought(R, sizeof *ac->inv),
                       .sym_to_val = nought(K, sizeof *ac->sym_to_val), .sym_to_idx = s2i, .id_idx = best_id,
                       .turn_sym = NONE, .carry_base = R, .max_digits = 1, .has_ring = have_ring, .has_xor_only = have_xor};
    for (size_t s = 0; s < K; s++) ac->sym_to_val[s] = NONE;
    for (size_t x = 0; x < R; x++) ac->inv[ac->val[x]] = ac->sym[x], ac->sym_to_val[ac->sym[x]] = ac->val[x];
    if (se->rings) (void)sh_chart_seed_rings(ac, se->rings);
    if (have_ring) sh_measure_smith(&se->tel, R);
    b->guard_law.kind = PRIOR_SINGLE;
    for (size_t oi = 0; oi < no; oi++) {
        AluKind kind = ALU_NONE; size_t sup = 0; Relation rel = {0}; Actions act = {0}; bool rel_ok = false, act_ok = false;
        if (ac->has_ring) {
            size_t add_ok = 0, sub_ok = 0, xor_ok = 0;
            for (size_t ia = 0; ia < R; ia++) for (size_t ib = 0; ib < R; ib++) {
                size_t ic = tbl[oi][ia * R + ib]; if (ic == NONE) continue;
                size_t va = ac->val[ia], vb = ac->val[ib], vc = ac->val[ic];
                if (sh_bp_add_mod(va, vb, R) == vc) add_ok++;
                if (sh_bp_sub_mod(va, vb, R) == vc) sub_ok++;
                if (!(R & (R - 1)) && sh_bp_xor(va, vb) == vc) xor_ok++;
                sup++;
            }
            if (sup >= SH_MIN_SUP && add_ok == sup) kind = ALU_ADD;
            else if (sup >= SH_MIN_SUP && sub_ok == sup) kind = ALU_SUB;
            else if (sup >= SH_MIN_SUP && xor_ok == sup) kind = ALU_XOR;
            sh_measure_sq_defect(&se->tel, ac, tbl[oi], R, true);
        } else if (ac->has_xor_only) {
            size_t xor_ok = 0;
            for (size_t ia = 0; ia < R; ia++) for (size_t ib = 0; ib < R; ib++) {
                size_t ic = tbl[oi][ia * R + ib]; if (ic == NONE) continue;
                if (sh_bp_xor(ac->val[ia], ac->val[ib]) == ac->val[ic]) xor_ok++;
                sup++;
            }
            if (sup >= SH_MIN_SUP && xor_ok == sup) kind = ALU_XOR;
        }
        if (kind == ALU_NONE) {
            Corroboration cor = {0}; relation_init(&rel, SH_THREE, 1); size_t cnt = 0;
            for (size_t ia = 0; ia < R; ia++) for (size_t ib = 0; ib < R; ib++) {
                size_t ic = tbl[oi][ia * R + ib]; if (ic == NONE) continue;
                size_t y[SH_THREE] = {1, ac->val[ia], ac->val[ib]}, x[1] = {ac->val[ic]}; corroborate(&cor, &rel, y, x), cnt++;
            }
            corroboration_free(&cor), relation_seal(&rel);
            bool exact = cnt >= SH_MIN_SUP && rel.rank >= SH_THREE;
            for (size_t ia = 0; ia < R && exact; ia++) for (size_t ib = 0; ib < R && exact; ib++) {
                size_t ic = tbl[oi][ia * R + ib]; if (ic == NONE) continue;
                size_t y[SH_THREE] = {1, ac->val[ia], ac->val[ib]}, out[1] = {0};
                exact = relation_ports(&rel, y, NULL, out) && out[0] == ac->val[ic];
            }
            if (exact) kind = ALU_AFFINE, rel_ok = true, sup = cnt; else relation_free(&rel);
        }
        if (kind == ALU_NONE) {
            actions_init(&act, SH_TWO, R); size_t obs = 0;
            for (size_t ia = 0; ia < R; ia++) for (size_t ib = 0; ib < R; ib++) {
                size_t ic = tbl[oi][ia * R + ib]; if (ic == NONE) continue;
                size_t x[SH_TWO] = {ia, ib}, h_op = sh_hash_span(oname[oi], olen[oi]);
                (void)actions_read(&act, x, ic), obs++;
                Receipt rcpt[SH_TWO] = {{0, h_op != b->prev_op_hash ? 1 : 0}, {1, (ac->id_idx != NONE && ic == ac->id_idx) ? 1 : 0}};
                (void)prerequisite(&b->guard_law, &b->guard_recent, 1, rcpt[1].value);
                recent_install(&b->guard_recent, rcpt, SH_TWO), b->prev_op_hash = h_op;
            }
            if (obs >= SH_MIN_SUP && act.tested >= SH_MIN_SUP && act.right == act.tested && !act.ambiguous)
                kind = ALU_ACTION, act_ok = true, sup = obs;
            else actions_free(&act);
        }
        if (kind != ALU_NONE) {
            b->ops = room_for(b->ops, &b->ops_cap, b->n_ops + 1, sizeof *b->ops);
            size_t oid = b->n_ops++;
            b->ops[oid] = (CodecOpMap){.codec_id = NONE, .op_name = sh_dup_words(oname[oi], olen[oi]), .op_len = olen[oi],
                                       .canon_id = NONE, .alpha_id = aid, .kind = kind, .comp1 = NONE, .comp2 = NONE,
                                       .support = sup, .rel = rel, .rel_ok = rel_ok, .act = act, .act_ok = act_ok};
            (void)sh_canon_register_or_merge(se, oid), any_op++;
        }
    }
    if (any_op && any_op == no) {
        sc->alu = room_for(sc->alu, &sc->alu_cap, sc->n_alu + 1, sizeof *sc->alu);
        sc->alu[sc->n_alu++] = (AluBinding){out_s, op_s, a_s, b_s, NONE, NONE, NONE, a_s, b_s, aid, ALU_NONE, 0, sc->n_rec, false, false};
        sc->has_law = true;
    } else while (any_op--) sh_op_free(&b->ops[--b->n_ops]);
    for (size_t oi = 0; oi < no; oi++) free(oname[oi]), free(tbl[oi]);
    free(oname), free(olen), free(tbl);
}
void sh_discover_alu_direct_composed(ShapeBody *b, ShSchema *sc) {
    if (!b->n_ops || sc->n_rec < SH_MIN_SUP || sc->n_alu) return;
    size_t out_s = NONE, a_s = NONE, b_s = NONE, op_s = NONE;
    for (size_t t = sc->n_toks; t-- > 0;)
        if (sc->slot[t].is_keyval && sh_slot_is_fixed_var(sc, t, 1) && sc->slot[t].max_len == 1) {
            if (out_s == NONE) out_s = t; else if (b_s == NONE) b_s = t; else if (a_s == NONE) a_s = t;
        }
    if (out_s == NONE || a_s == NONE || b_s == NONE) return;
    for (size_t t = b_s + 1; t < out_s; t++) if (!sc->slot[t].is_const && !sc->slot[t].is_keyval) { op_s = t; break; }
    if (op_s == NONE) for (size_t t = b_s + 1; t < out_s && op_s == NONE; t++)
        if (sc->slot[t].is_const && !sc->slot[t].is_keyval)
            for (size_t d = 1; d + 1 < sc->slot[t].pfx_len; d++)
                if (sh_find_op_by_name(b, sc->slot[t].pfx, d) != NONE && sh_find_op_by_name(b, sc->slot[t].pfx + d + 1, sc->slot[t].pfx_len - d - 1) != NONE)
                    { op_s = t; break; }
    if (op_s == NONE) return;
    size_t aid = b->ops[0].alpha_id, best_mode = ALU_NONE, best_ok = 0; const AlphaChart *ac = &b->alpha[aid];
    static const size_t modes[SH_FOUR] = {ALU_COMP_ZB, ALU_COMP_ZA, ALU_COMP_AZ, ALU_COMP_BZ};
    for (size_t mi = 0; mi < SH_FOUR; mi++) {
        size_t mode = modes[mi], ok_r = 0; bool valid = true;
        for (size_t r = 0; r < sc->n_rec && valid; r++) {
            const ShRec *rc = &sc->rec[r]; const size_t *nm = rc->bytes + rc->tok[op_s].off; size_t nl = rc->tok[op_s].len;
            size_t va = ac->sym_to_val[rc->bytes[rc->tok[a_s].off]], vb = ac->sym_to_val[rc->bytes[rc->tok[b_s].off]], vc = ac->sym_to_val[rc->bytes[rc->tok[out_s].off]];
            if (va == NONE || vb == NONE || vc == NONE) { valid = false; break; }
            bool matched = false;
            for (size_t d = 1; d + 1 < nl && !matched; d++) {
                size_t o1 = sh_find_op_by_name(b, nm, d), o2 = sh_find_op_by_name(b, nm + d + 1, nl - d - 1);
                if (o1 == NONE || o2 == NONE) continue;
                if (sh_eval_comp_op(b, mode, o1, o2, va, vb) != vc) { valid = false; break; }
                matched = true, ok_r++;
            }
            if (valid && !matched) {
                size_t ox = sh_find_op_by_name(b, nm, nl);
                if (ox != NONE && sh_eval_any_op(b, ox, va, vb) == vc) ok_r++; else valid = false;
            }
        }
        if (valid && ok_r >= SH_MIN_SUP && ok_r > best_ok) best_mode = mode, best_ok = ok_r;
    }
    if (best_mode == ALU_NONE) return;
    sc->alu = room_for(sc->alu, &sc->alu_cap, sc->n_alu + 1, sizeof *sc->alu);
    sc->alu[sc->n_alu++] = (AluBinding){out_s, op_s, a_s, b_s, NONE, NONE, NONE, a_s, b_s, aid, best_mode, 0, best_ok, false, true};
    sc->has_law = true;
}
void sh_discover_alu_trace(ShapeEngine *se, ShSchema *sc) {
    ShapeBody *b = se->body;
    if (!b->n_ops || sc->n_rec < SH_MIN_SUP || sc->n_alu) return;
    size_t nt = sc->n_toks, aid = b->ops[0].alpha_id, bound_n = 0; const AlphaChart *ac = &b->alpha[aid];
    for (size_t out_s = 0; out_s < nt; out_s++) {
        const ShSlot *osl = &sc->slot[out_s];
        if (!osl->is_keyval || !sh_slot_is_fixed_var(sc, out_s, 1) || osl->max_len != 1) continue;
        for (size_t op_s = 0; op_s + SH_THREE < out_s; op_s++) {
            if (sc->slot[op_s].is_const || sc->slot[op_s].is_keyval) continue;
            size_t dst_s = op_s + 1, arg1_s = op_s + SH_TWO, arg2_s = op_s + SH_THREE;
            if (!sc->slot[dst_s].is_const || !sc->slot[arg1_s].is_const || !sc->slot[arg2_s].is_const) continue;
            if (!sh_span_eq(sc->slot[dst_s].pfx, sc->slot[dst_s].pfx_len, osl->key, osl->key_len)) continue;
            size_t src1 = find_kv_before(sc, sc->slot[arg1_s].pfx, sc->slot[arg1_s].pfx_len, out_s);
            size_t src2 = find_kv_before(sc, sc->slot[arg2_s].pfx, sc->slot[arg2_s].pfx_len, out_s);
            if (src1 == NONE || src2 == NONE) continue;
            size_t ok_r = 0; bool valid = true;
            for (size_t r = 0; r < sc->n_rec && valid; r++) {
                const ShRec *rc = &sc->rec[r]; size_t op_id = sh_find_op_by_name(b, rc->bytes + rc->tok[op_s].off, rc->tok[op_s].len);
                if (op_id == NONE) { valid = false; break; }
                size_t va = ac->sym_to_val[rc->bytes[rc->tok[src1].off]], vb = ac->sym_to_val[rc->bytes[rc->tok[src2].off]], vc = ac->sym_to_val[rc->bytes[rc->tok[out_s].off]];
                if (va == NONE || vb == NONE || vc == NONE || sh_eval_any_op(b, op_id, va, vb) != vc) { valid = false; break; }
                ok_r++;
            }
            if (valid && ok_r >= SH_MIN_SUP) {
                sc->alu = room_for(sc->alu, &sc->alu_cap, sc->n_alu + 1, sizeof *sc->alu);
                sc->alu[sc->n_alu++] = (AluBinding){out_s, op_s, src1, src2, dst_s, arg1_s, arg2_s, src1, src2, aid, ALU_NONE, 0, ok_r, false, false};
                if (se->slots.slot_bind) se->slots.slot_bind(se->slots.ctx, out_s, aid, 1);
                bound_n++; break;
            }
        }
    }
    if (bound_n) { sc->has_law = true; se->laws_dag++; return; }
    size_t kv[SH_BYTE], n_kv = 0;
    for (size_t t = 0; t < nt && n_kv < SH_BYTE; t++)
        if (sc->slot[t].is_keyval && sh_slot_is_fixed_var(sc, t, 1) && sc->slot[t].max_len == 1) kv[n_kv++] = t;
    if (n_kv < SH_FOUR) return;
    for (size_t oi = SH_TWO; oi < n_kv; oi++) {
        size_t out_s = kv[oi]; bool matched = false;
        for (size_t ia = 0; ia < oi && !matched; ia++) for (size_t ib = 0; ib < oi && !matched; ib++) {
            if (ia == ib) continue;
            for (size_t op_id = 0; op_id < b->n_ops && !matched; op_id++) {
                size_t ok_r = 0; bool valid = true;
                for (size_t r = 0; r < sc->n_rec && valid; r++) {
                    const ShRec *rc = &sc->rec[r];
                    size_t va = ac->sym_to_val[rc->bytes[rc->tok[kv[ia]].off]], vb = ac->sym_to_val[rc->bytes[rc->tok[kv[ib]].off]], vc = ac->sym_to_val[rc->bytes[rc->tok[out_s].off]];
                    if (va == NONE || vb == NONE || vc == NONE || sh_eval_any_op(b, op_id, va, vb) != vc) { valid = false; break; }
                    ok_r++;
                }
                if (valid && ok_r >= SH_MIN_SUP) {
                    sc->alu = room_for(sc->alu, &sc->alu_cap, sc->n_alu + 1, sizeof *sc->alu);
                    sc->alu[sc->n_alu++] = (AluBinding){out_s, 0, kv[ia], kv[ib], NONE, NONE, NONE, kv[ia], kv[ib], aid, ALU_NONE, op_id, ok_r, true, false};
                    bound_n++, matched = true;
                }
            }
        }
    }
    if (bound_n) sc->has_law = true, se->laws_dag++;
}

/* ---- Multi-codec BoundaryCodec + Positional Carry + DAG Law Discovery ----------------------- */
static bool eval_call_frame(const ShapeBody *b, const CallForest *cf, size_t fid, const size_t *buf,
                            Count *mag_out, bool *neg_out, const AlphaChart **ac_out) {
    if (fid == NONE || fid >= cf->n_frames) return false;
    const CallFrame *fr = &cf->frame[fid]; const size_t *opn = buf + fr->op.off; size_t opl = fr->op.len, oid = NONE;
    for (size_t i = 0; i < b->n_ops; i++)
        if (b->ops[i].kind != ALU_NONE && b->ops[i].codec_id == fr->codec_id && sh_span_eq(b->ops[i].op_name, b->ops[i].op_len, opn, opl)) { oid = i; break; }
    if (oid == NONE) for (size_t i = 0; i < b->n_ops; i++)
        if (b->ops[i].kind != ALU_NONE && sh_span_eq(b->ops[i].op_name, b->ops[i].op_len, opn, opl)) { oid = i; break; }
    if (oid == NONE || fr->n_args != SH_TWO) return false;
    const CodecOpMap *op = &b->ops[oid]; const AlphaChart *ac = &b->alpha[op->alpha_id];
    Count va = {0}, vb = {0}; bool na = false, nb = false, ok = true;
    for (size_t k = 0; k < SH_TWO && ok; k++) {
        Count *dst = k ? &vb : &va; bool *dn = k ? &nb : &na;
        if (fr->arg_frame[k] != NONE) { const AlphaChart *sub = NULL; ok = eval_call_frame(b, cf, fr->arg_frame[k], buf, dst, dn, &sub); }
        else ok = sh_parse_int_chart(ac, buf + fr->args[k].off, fr->args[k].len, dst, dn);
    }
    if (!ok) { count_free(&va), count_free(&vb); return false; }
    bool res_neg = false; count_of(mag_out, 0);
    if (op->kind == ALU_ADD || op->kind == ALU_SUB) {
        bool b_neg = nb; if (op->kind == ALU_SUB) b_neg = !nb;
        if (na == b_neg) { count_add(mag_out, &va, &vb); if (mag_out->n) res_neg = na; }
        else { Way w = SAME; count_difference(mag_out, &w, &va, &vb); if (w == ABOVE) res_neg = na; else if (w == BELOW) res_neg = b_neg; }
    } else if (op->kind == ALU_MUL) { count_multiply(mag_out, &va, &vb); res_neg = mag_out->n && (na != nb); }
    else if (op->kind == ALU_DIV && vb.n) { Count rem = {0}; count_divide(mag_out, &rem, &va, &vb); ok = !rem.n; count_free(&rem); res_neg = mag_out->n && (na != nb); }
    else if (op->kind == ALU_MOD && vb.n) { Count q = {0}; count_divide(&q, mag_out, &va, &vb); count_free(&q); res_neg = mag_out->n && na; }
    else ok = false;
    count_free(&va), count_free(&vb);
    if (!ok) return false;
    if (neg_out) *neg_out = res_neg;
    if (ac_out) *ac_out = ac;
    return true;
}
static size_t rec_cluster_sig(const RawCallRec *rc, const bool *is_open, const bool *is_close, size_t K) {
    bool has_br = false; size_t tok_s = rc->tok_sep == NONE ? 0 : rc->tok_sep + 1, n_sp = 0;
    for (size_t i = 0; i < rc->len; i++) {
        if (rc->bytes[i] < K && ((is_open && is_open[rc->bytes[i]]) || (is_close && is_close[rc->bytes[i]]))) has_br = true;
        if (rc->tok_sep != NONE && rc->bytes[i] == rc->tok_sep) n_sp++;
    }
    return (rc->rec_sep << SH_SIXTEEN) ^ (tok_s << SH_EIGHT) ^ (has_br ? SH_TWO : 0) ^ (n_sp >= SH_THREE ? 1 : 0);
}
static size_t try_div_mod_alpha(const ShapeBody *b, const CallForest *const *fs, const size_t *const *bufs, size_t n_ex, bool *is_mod) {
    if (n_ex < SH_MIN_CARRY_EQ) return NONE;
    for (size_t ai = 0; ai < b->n_alpha; ai++) {
        const AlphaChart *ac = &b->alpha[ai]; if (!ac->has_ring) continue;
        for (size_t mode = 0; mode < SH_TWO; mode++) {
            bool ok = true;
            for (size_t i = 0; i < n_ex && ok; i++) {
                const CallFrame *rf = &fs[i]->frame[fs[i]->root];
                Count va = {0}, vb = {0}, vc = {0}, q = {0}, rem = {0}; bool na = false, nb = false, nc = false;
                ok = sh_parse_int_chart(ac, bufs[i] + rf->args[0].off, rf->args[0].len, &va, &na) &&
                     sh_parse_int_chart(ac, bufs[i] + rf->args[1].off, rf->args[1].len, &vb, &nb) &&
                     sh_parse_int_chart(ac, bufs[i] + rf->outs[0].off, rf->outs[0].len, &vc, &nc) && vb.n != 0;
                if (ok) {
                    count_divide(&q, &rem, &va, &vb);
                    bool xn = na ? !nb : nb;
                    ok = !mode ? (!rem.n && count_order(&q, &vc) == SAME && (!q.n || (xn == nc)))
                               : (count_order(&rem, &vc) == SAME && (!rem.n || na == nc));
                }
                count_free(&va), count_free(&vb), count_free(&vc), count_free(&q), count_free(&rem);
            }
            if (ok) { *is_mod = mode == 1; return ai; }
        }
    }
    return NONE;
}
void sh_discover_codec_laws(ShapeEngine *se, bool discover_bc) {
    ShapeBody *b = se->body; size_t nc = b->n_calls, K = se->kinds ? se->kinds : SH_BYTE;
    if (nc < SH_TWO) return;
    if (discover_bc) {
        bool is_open[SH_BYTE] = {0}, is_close[SH_BYTE] = {0};
        for (size_t s = 0; s < K && s < SH_BYTE; s++) {
            size_t role = sh_jb_bracket(se, s);
            if (role == 1) is_open[s] = true; else if (role == SH_TWO) is_close[s] = true;
        }
        size_t *sigs = nought(nc, sizeof *sigs), *uniq = nought(nc, sizeof *uniq), n_grp = 0;
        for (size_t i = 0; i < nc; i++) {
            sigs[i] = rec_cluster_sig(&b->calls[i], is_open, is_close, K); bool f = false;
            for (size_t g = 0; g < n_grp && !f; g++) f = uniq[g] == sigs[i];
            if (!f) uniq[n_grp++] = sigs[i];
        }
        for (size_t g = 0; g < n_grp; g++) {
            const size_t **recs = nought(nc, sizeof *recs); size_t *lens = nought(nc, sizeof *lens), nr = 0, rsep = NONE, tsep = NONE;
            for (size_t i = 0; i < nc; i++) if (sigs[i] == uniq[g])
                recs[nr] = b->calls[i].bytes, lens[nr] = b->calls[i].len, rsep = b->calls[i].rec_sep, tsep = b->calls[i].tok_sep, nr++;
            if (nr >= SH_TWO) boundary_codec_discover(&b->bc, recs, lens, nr, rsep, tsep, b->bind_sym, is_open, is_close, K);
            free(recs), free(lens);
        }
        /* Cross-rec_sep paired-line trigger discovery (e.g. "add(2,7)\n9"). */
        size_t *psigs = nought(nc, sizeof *psigs), *puniq = nought(nc, sizeof *puniq), npg = 0;
        for (size_t i = 0; i < nc; i++) {
            const RawCallRec *rc = &b->calls[i]; if (!rc->prev_len || !rc->len) { psigs[i] = NONE; continue; }
            psigs[i] = (rc->rec_sep << SH_SIXTEEN) ^ ((rc->tok_sep == NONE ? 0 : rc->tok_sep + 1) << SH_EIGHT);
            bool f = false; for (size_t g = 0; g < npg && !f; g++) f = puniq[g] == psigs[i];
            if (!f) puniq[npg++] = psigs[i];
        }
        for (size_t g = 0; g < npg; g++) {
            const size_t **pr = nought(nc, sizeof *pr), **rc = nought(nc, sizeof *rc);
            size_t *pl = nought(nc, sizeof *pl), *rl = nought(nc, sizeof *rl), np = 0, rsep = NONE, tsep = NONE;
            for (size_t i = 0; i < nc; i++) if (psigs[i] == puniq[g]) {
                const RawCallRec *x = &b->calls[i]; size_t dc = NONE, dt = NONE, dp = NONE, dr = NONE;
                CutSRState s0 = cut_sr_classify(&b->bc, NULL, 0, x->prev_bytes, x->prev_len, &dc, &dt, &dp, &dr);
                CutSRState s1 = cut_sr_classify(&b->bc, NULL, 0, x->bytes, x->len, &dc, &dt, &dp, &dr);
                if (s0 == CUT_OPEN_TRIG || s0 == CUT_RESP || s0 == CUT_CLOSED || s1 == CUT_OPEN_TRIG || s1 == CUT_RESP || s1 == CUT_CLOSED) continue;
                pr[np] = x->prev_bytes, pl[np] = x->prev_len, rc[np] = x->bytes, rl[np] = x->len, rsep = x->rec_sep, tsep = x->tok_sep, np++;
            }
            if (np >= SH_TWO) boundary_codec_discover_paired(&b->bc, pr, pl, rc, rl, np, rsep, tsep, is_open, is_close, K);
            free(pr), free(pl), free(rc), free(rl);
        }
        free(psigs), free(puniq), free(sigs), free(uniq);
    }
    size_t bound_codecs = 0;
    for (size_t ci = 0; ci < b->bc.n_codecs; ci++) {
        if (!b->bc.codec[ci].settled) continue;
        const CodecEntry *ce = &b->bc.codec[ci];
        CallForest *cfs = nought(nc, sizeof *cfs); const CallForest **cfp = nought(nc, sizeof *cfp);
        const size_t **bufp = nought(nc, sizeof *bufp); size_t nf = 0;
        for (size_t i = 0; i < nc; i++) {
            const RawCallRec *rc = &b->calls[i]; CallForest cf;
            if (!boundary_codec_parse_fixity(&b->bc, rc->prev_bytes, rc->prev_len, rc->bytes, rc->len, ci, &cf)) continue;
            if (cf.root == NONE || cf.frame[cf.root].n_args != SH_TWO || !cf.frame[cf.root].n_outs) continue;
            if (cf.frame[cf.root].arg_frame[0] != NONE || cf.frame[cf.root].arg_frame[1] != NONE) continue;
            cfs[nf] = cf, cfp[nf] = &cfs[nf], bufp[nf] = ce->has_paired_line ? rc->prev_bytes : rc->bytes, nf++;
        }
        if (nf >= SH_TWO) {
            bool *used = nought(nf, sizeof *used), codec_bound = false;
            for (size_t i = 0; i < nf; i++) {
                if (used[i]) continue;
                const CallFrame *r0 = &cfs[i].frame[cfs[i].root];
                const size_t *onm = bufp[i] + r0->op.off; size_t ol = r0->op.len, no = 0;
                const CallForest **ocf = nought(nf, sizeof *ocf); const size_t **obf = nought(nf, sizeof *obf);
                for (size_t k = i; k < nf; k++) if (!used[k]) {
                    const CallFrame *rk = &cfs[k].frame[cfs[k].root];
                    if (sh_span_eq(bufp[k] + rk->op.off, rk->op.len, onm, ol)) used[k] = true, ocf[no] = cfp[k], obf[no] = bufp[k], no++;
                }
                if (ce->has_paired_line) {
                    /* Verify paired-line outputs directly against raw rhs via temporary combined check? */
                    /* Build single-buffer views when paired_line so outs[0] lives in rc->bytes! */
                    size_t **cbufs = nought(no, sizeof *cbufs); CallForest *ccfs = nought(no, sizeof *ccfs);
                    const CallForest **ccfp = nought(no, sizeof *ccfp); const size_t **cbufp = nought(no, sizeof *cbufp);
                    size_t m = 0;
                    for (size_t k = 0; k < nc && m < no; k++) {
                        const RawCallRec *rc = &b->calls[k]; CallForest cf;
                        if (!boundary_codec_parse_fixity(&b->bc, rc->prev_bytes, rc->prev_len, rc->bytes, rc->len, ci, &cf)) continue;
                        if (cf.root == NONE || cf.frame[cf.root].n_args != SH_TWO || !cf.frame[cf.root].n_outs) continue;
                        if (!sh_span_eq(rc->prev_bytes + cf.frame[cf.root].op.off, cf.frame[cf.root].op.len, onm, ol)) continue;
                        size_t *comb = nought(rc->prev_len + rc->len, sizeof *comb);
                        memcpy(comb, rc->prev_bytes, rc->prev_len * sizeof *comb);
                        memcpy(comb + rc->prev_len, rc->bytes, rc->len * sizeof *comb);
                        cf.frame[cf.root].outs[0].off += rc->prev_len;
                        cbufs[m] = comb, cbufp[m] = comb, ccfs[m] = cf, ccfp[m] = &ccfs[m], m++;
                    }
                    bool is_sub = false, is_mul = false, is_mod = false;
                    size_t aid = sh_solve_positional_chart(se, ccfp, cbufp, m, K, &is_sub, &is_mul);
                    AluKind ak = is_mul ? ALU_MUL : (is_sub ? ALU_SUB : ALU_ADD);
                    if (aid == NONE) { aid = try_div_mod_alpha(b, ccfp, cbufp, m, &is_mod); ak = is_mod ? ALU_MOD : ALU_DIV; }
                    if (aid != NONE) {
                        b->ops = room_for(b->ops, &b->ops_cap, b->n_ops + 1, sizeof *b->ops);
                        size_t oid = b->n_ops++;
                        b->ops[oid] = (CodecOpMap){.codec_id = ci, .op_name = sh_dup_words(onm, ol), .op_len = ol, .canon_id = NONE,
                                                   .alpha_id = aid, .kind = ak, .comp1 = NONE, .comp2 = NONE, .support = m};
                        (void)sh_canon_register_or_merge(se, oid), sh_measure_smith(&se->tel, b->alpha[aid].alpha_len), codec_bound = true;
                    } else if (sh_try_bridge_transfer(se, ci, onm, ol, ccfp, cbufp, m)) codec_bound = true;
                    for (size_t k = 0; k < m; k++) free(cbufs[k]);
                    free(cbufs), free(cbufp), free(ccfs), free(ccfp);
                } else {
                    bool is_sub = false, is_mul = false, is_mod = false;
                    size_t aid = sh_solve_positional_chart(se, ocf, obf, no, K, &is_sub, &is_mul);
                    AluKind ak = is_mul ? ALU_MUL : (is_sub ? ALU_SUB : ALU_ADD);
                    if (aid == NONE) { aid = try_div_mod_alpha(b, ocf, obf, no, &is_mod); ak = is_mod ? ALU_MOD : ALU_DIV; }
                    if (aid != NONE) {
                        b->ops = room_for(b->ops, &b->ops_cap, b->n_ops + 1, sizeof *b->ops);
                        size_t oid = b->n_ops++;
                        b->ops[oid] = (CodecOpMap){.codec_id = ci, .op_name = sh_dup_words(onm, ol), .op_len = ol, .canon_id = NONE,
                                                   .alpha_id = aid, .kind = ak, .comp1 = NONE, .comp2 = NONE, .support = no};
                        (void)sh_canon_register_or_merge(se, oid), sh_measure_smith(&se->tel, b->alpha[aid].alpha_len), codec_bound = true;
                    } else if (sh_try_bridge_transfer(se, ci, onm, ol, ocf, obf, no)) codec_bound = true;
                }
                free(ocf), free(obf);
            }
            if (codec_bound) bound_codecs++;
            free(used);
        }
        free(cfs), free(cfp), free(bufp);
    }
    se->tel.n_codecs_bound = bound_codecs, se->tel.n_canon_laws = b->n_canon;
}

/* ---- Upgraded TemplateLaw (op_idx starts from 0, n_ops >= 1, multi-line def blocks) --------- */
typedef struct { const size_t *bytes; size_t bytes_len, na, sc_idx, n_lines; ShSpan *a; bool *is_sep; } TmplRec;

void sh_tmpl_free(TemplateLaw *tl) {
    for (size_t i = 0; i < tl->n_pfx; i++) free(tl->lit[i]);
    free(tl->is_arg), free(tl->is_op), free(tl->lit), free(tl->lit_len), free(tl->arg_pos);
    for (size_t i = 0; i < tl->n_br; i++) {
        free(tl->br[i].op);
        for (size_t k = 0; k < tl->br[i].n_tail; k++) free(tl->br[i].tail[k].bytes);
        free(tl->br[i].tail);
    }
    free(tl->br), *tl = (TemplateLaw){0};
}
static void tmpl_push_pc(TmplPiece **pcs, size_t *npc, size_t *pcc, size_t kind, size_t ai, const size_t *src, size_t len) {
    *pcs = room_for(*pcs, pcc, *npc + 1, sizeof **pcs);
    (*pcs)[(*npc)++] = (TmplPiece){kind, ai, kind == TMPL_LIT ? sh_dup_words(src, len) : NULL, len};
}
static size_t tmpl_subtok(const size_t *buf, size_t len, size_t tok_sep, const bool *seps, size_t K, ShSpan *out, bool *is_sep, size_t max_out) {
    size_t n = 0, i = 0;
    while (i < len) {
        while (i < len && buf[i] == tok_sep) i++;
        if (i == len) break;
        if (n >= max_out) return NONE;
        if (buf[i] < K && seps[buf[i]]) { out[n] = (ShSpan){i, 1}, is_sep[n++] = true, i++; continue; }
        size_t st = i; while (i < len && buf[i] != tok_sep && !(buf[i] < K && seps[buf[i]])) i++;
        out[n] = (ShSpan){st, i - st}, is_sep[n++] = false;
    }
    return n;
}
static bool tmpl_atom_eq(const TmplRec *r1, size_t i1, const TmplRec *r2, size_t i2) {
    return sh_span_eq(r1->bytes + r1->a[i1].off, r1->a[i1].len, r2->bytes + r2->a[i2].off, r2->a[i2].len);
}
static bool tmpl_instantiate(const TmplBranch *br, const ShSpan *args, const size_t *buf, size_t *out, size_t cap, size_t *out_len) {
    size_t pos = 0;
    for (size_t k = 0; k < br->n_tail; k++) {
        const TmplPiece *pc = &br->tail[k];
        const size_t *src = pc->kind == TMPL_ARG ? buf + args[pc->arg_idx].off : pc->bytes;
        size_t sl = pc->kind == TMPL_ARG ? args[pc->arg_idx].len : pc->len;
        if (pos + sl > cap) return false;
        if (sl) memcpy(out + pos, src, sl * sizeof *out);
        pos += sl;
    }
    return *out_len = pos, true;
}
void sh_discover_templates(ShapeEngine *se) {
    ShapeBody *b = se->body; size_t K = se->kinds;
    if (!K || b->tok_sep == NONE || b->rec_sep == NONE || !b->n_schema) return;
    if (b->tmpl_sep_cap != K || !b->tmpl_sep)
        free(b->tmpl_sep), b->tmpl_sep = nought(K, sizeof *b->tmpl_sep), b->tmpl_sep_cap = K;
    memset(b->tmpl_sep, 0, K * sizeof *b->tmpl_sep);
    if (b->tok_sep < K) b->tmpl_sep[b->tok_sep] = true;
    if (b->rec_sep < K) b->tmpl_sep[b->rec_sep] = true;
    for (size_t s = 0; s < K; s++) if (sh_jb_sep(se, s) || sh_jb_bracket(se, s) || boundary_codec_is_cue(&b->bc, s)) b->tmpl_sep[s] = true;
    TmplRec *pool = NULL; size_t npool = 0, pcap = 0; ShSpan tmp_a[SH_PLACE_BUF]; bool tmp_s[SH_PLACE_BUF];
    for (size_t s = 0; s < b->n_schema; s++) {
        if (b->schema[s].has_law) continue;
        size_t nr = b->schema[s].n_rec, r0 = nr > (SH_BYTE >> SH_TWO) ? nr - (SH_BYTE >> SH_TWO) : 0;
        for (size_t r = r0; r < nr; r++) {
            const ShRec *rc = &b->schema[s].rec[r];
            size_t na = tmpl_subtok(rc->bytes, rc->bytes_len, b->tok_sep, b->tmpl_sep, K, tmp_a, tmp_s, SH_PLACE_BUF);
            if (na == NONE || na < SH_FOUR) continue;
            size_t nl = 0; for (size_t t = 0; t < na; t++) if (tmp_s[t] && rc->bytes[tmp_a[t].off] == b->rec_sep) nl++;
            pool = room_for(pool, &pcap, npool + 1, sizeof *pool);
            TmplRec *tr = &pool[npool++];
            *tr = (TmplRec){rc->bytes, rc->bytes_len, na, s, nl, nought(na, sizeof *tr->a), nought(na, sizeof *tr->is_sep)};
            memcpy(tr->a, tmp_a, na * sizeof *tr->a), memcpy(tr->is_sep, tmp_s, na * sizeof *tr->is_sep);
        }
    }
    bool *used = npool ? nought(npool, sizeof *used) : NULL;
    for (size_t g0 = 0; g0 < npool; g0++) {
        if (used[g0]) continue;
        size_t grp[SH_BYTE], ng = 0; grp[ng++] = g0;
        for (size_t i = g0 + 1; i < npool && ng < (SH_BYTE >> 1); i++)
            if (!used[i] && pool[i].n_lines == pool[g0].n_lines && tmpl_atom_eq(&pool[g0], 0, &pool[i], 0)) grp[ng++] = i;
        if (ng < SH_TWO) continue;
        size_t min_na = pool[grp[0]].na, op_idx = NONE;
        for (size_t i = 1; i < ng; i++) if (pool[grp[i]].na < min_na) min_na = pool[grp[i]].na;
        for (size_t t = 0; t < min_na && op_idx == NONE; t++) {
            bool diff = false;
            for (size_t i = 1; i < ng && !diff; i++) diff = !tmpl_atom_eq(&pool[grp[0]], t, &pool[grp[i]], t);
            if (diff && !pool[grp[0]].is_sep[t]) op_idx = t;
        }
        if (op_idx == NONE) op_idx = 0;
        size_t n_pfx = op_idx + 1, n_args = 0; bool *var_pos = nought(min_na, sizeof *var_pos);
        for (; n_pfx < min_na; n_pfx++) {
            bool stop = false, varies = false;
            for (size_t i = 1; i < ng && !stop; i++) if (!tmpl_atom_eq(&pool[grp[0]], n_pfx, &pool[grp[i]], n_pfx)) varies = true;
            for (size_t i = 0; i < ng && !stop; i++) if (!pool[grp[i]].is_sep[n_pfx])
                for (size_t q = 0; q < n_pfx; q++)
                    if (q != op_idx && !pool[grp[i]].is_sep[q] && tmpl_atom_eq(&pool[grp[i]], q, &pool[grp[i]], n_pfx)) stop = true;
            if (stop) break;
            if (varies) var_pos[n_pfx] = true;
        }
        if (n_pfx <= op_idx + 1) { free(var_pos); continue; }
        bool *is_arg = nought(n_pfx, sizeof *is_arg);
        for (size_t q = 0; q < n_pfx; q++) if (q != op_idx && !pool[grp[0]].is_sep[q] && var_pos[q]) is_arg[q] = true, n_args++;
        if (!n_args) { free(var_pos), free(is_arg); continue; }
        TemplateLaw tl = {.is_arg = is_arg, .is_op = nought(n_pfx, sizeof *tl.is_op), .lit = nought(n_pfx, sizeof *tl.lit),
                          .lit_len = nought(n_pfx, sizeof *tl.lit_len), .n_pfx = n_pfx, .op_idx = op_idx,
                          .arg_pos = nought(n_args, sizeof *tl.arg_pos), .n_args = n_args};
        tl.is_op[op_idx] = true;
        for (size_t q = 0, ai = 0; q < n_pfx; q++) {
            if (is_arg[q]) tl.arg_pos[ai++] = q;
            else if (q != op_idx) tl.lit[q] = sh_dup_words(pool[grp[0]].bytes + pool[grp[0]].a[q].off, pool[grp[0]].a[q].len), tl.lit_len[q] = pool[grp[0]].a[q].len;
        }
        size_t chk_buf[SH_PLACE_BUF];
        for (size_t i = 0; i < ng; i++) {
            const TmplRec *r0 = &pool[grp[i]]; bool dup = false;
            for (size_t k = 0; k < i && !dup; k++) dup = tmpl_atom_eq(r0, op_idx, &pool[grp[k]], op_idx);
            if (dup) continue;
            size_t cur = r0->a[n_pfx - 1].off + r0->a[n_pfx - 1].len, npc = 0, pcc = 0, op_cnt = 0; TmplPiece *pcs = NULL;
            for (size_t t = n_pfx; t < r0->na; t++) {
                size_t ma = NONE;
                if (!r0->is_sep[t]) for (size_t k = 0; k < n_args; k++) if (tmpl_atom_eq(r0, tl.arg_pos[k], r0, t)) { ma = k; break; }
                if (ma == NONE) continue;
                if (r0->a[t].off > cur) tmpl_push_pc(&pcs, &npc, &pcc, TMPL_LIT, 0, r0->bytes + cur, r0->a[t].off - cur);
                tmpl_push_pc(&pcs, &npc, &pcc, TMPL_ARG, ma, NULL, 0), cur = r0->a[t].off + r0->a[t].len;
            }
            if (r0->bytes_len > cur) tmpl_push_pc(&pcs, &npc, &pcc, TMPL_LIT, 0, r0->bytes + cur, r0->bytes_len - cur);
            TmplBranch br = {sh_dup_words(r0->bytes + r0->a[op_idx].off, r0->a[op_idx].len), r0->a[op_idx].len, pcs, npc};
            bool br_ok = npc > 0;
            for (size_t k = 0; k < ng && br_ok; k++) {
                const TmplRec *rk = &pool[grp[k]]; if (!tmpl_atom_eq(r0, op_idx, rk, op_idx)) continue;
                op_cnt++; ShSpan args[SH_PLACE_BUF];
                for (size_t a2 = 0; a2 < n_args; a2++) args[a2] = rk->a[tl.arg_pos[a2]];
                size_t tst = rk->a[n_pfx - 1].off + rk->a[n_pfx - 1].len, clen = 0;
                br_ok = tmpl_instantiate(&br, args, rk->bytes, chk_buf, SH_PLACE_BUF, &clen) && sh_span_eq(chk_buf, clen, rk->bytes + tst, rk->bytes_len - tst);
            }
            if (br_ok && op_cnt >= SH_TWO) tl.br = room_for(tl.br, &tl.br_cap, tl.n_br + 1, sizeof *tl.br), tl.br[tl.n_br++] = br;
            else { free(br.op); for (size_t k = 0; k < br.n_tail; k++) free(br.tail[k].bytes); free(br.tail); }
        }
        if (tl.n_br >= 1) {
            for (size_t i = 0; i < ng; i++) used[grp[i]] = true, b->schema[pool[grp[i]].sc_idx].has_tmpl = true;
            b->tmpl = room_for(b->tmpl, &b->tmpl_cap, b->n_tmpl + 1, sizeof *b->tmpl), b->tmpl[b->n_tmpl++] = tl;
        } else sh_tmpl_free(&tl);
        free(var_pos);
    }
    free(used); for (size_t i = 0; i < npool; i++) free(pool[i].a), free(pool[i].is_sep);
    free(pool), b->tmpl_gen = ++sh_tmpl_uid;
}
void sh_rebuild_first_sym(ShapeEngine *se) {
    ShapeBody *b = se->body; size_t K = se->kinds ? se->kinds : 1;
    if (b->law_first_cap != K || !b->law_first_sym)
        free(b->law_first_sym), b->law_first_sym = nought(K, sizeof *b->law_first_sym), b->law_first_cap = K;
    else memset(b->law_first_sym, 0, K * sizeof *b->law_first_sym);
    b->law_any_free_first = false, b->n_law_schemas = b->n_law_idx = 0;
    for (size_t s = 0; s < b->n_schema; s++) {
        const ShSchema *sc = &b->schema[s];
        if (!sc->has_law || sc->first_pred_slot == NONE || !sc->n_toks) continue;
        b->n_law_schemas++;
        if (b->n_law_idx < SH_SCHEMA_CAP) b->law_idx[b->n_law_idx++] = s;
        const ShSlot *s0 = &sc->slot[0];
        if ((s0->is_const || s0->is_keyval) && s0->pfx_len > 0 && s0->pfx[0] < se->kinds) b->law_first_sym[s0->pfx[0]] = true;
        else b->law_any_free_first = true;
    }
    if (b->n_tmpl || b->n_canon) b->law_any_free_first = true;
}

/* ---- Prediction & Evidence-Calibrated cut_SR Wave Fusion ------------------------------------ */
static bool compute_slot_pred(const ShapeEngine *se, const ShSchema *sc, size_t slot_idx,
                              const size_t *buf, const ShSpan *sp, size_t n_have,
                              size_t *out_buf, size_t out_cap, size_t *out_len) {
    const ShapeBody *b = se->body; const ShSlot *sl = &sc->slot[slot_idx];
    if (sl->is_const) {
        if (sl->pfx_len > out_cap) return false;
        if (sl->pfx_len) memcpy(out_buf, sl->pfx, sl->pfx_len * sizeof *out_buf);
        return *out_len = sl->pfx_len, true;
    }
    for (size_t p = 0; p < sc->n_perm; p++) {
        const PermLaw *pl = &sc->perm[p];
        if (pl->out_s != slot_idx || pl->in_s >= n_have) continue;
        size_t L = pl->width; if (sp[pl->in_s].len != L || L > out_cap || sl->pfx_len > out_cap - L) continue;
        const size_t *inp = buf + sp[pl->in_s].off; size_t *dst = out_buf + sl->pfx_len;
        if (pl->kind == PERM_SINGLE || pl->kind == PERM_SPLIT_FIRST || pl->kind == PERM_SPLIT_SECOND) {
            if (pl->sel1_s >= n_have) continue;
            const MoveMap *mv = pl->kind == PERM_SINGLE ? find_move(b, buf + sp[pl->sel1_s].off, sp[pl->sel1_s].len, L)
                : sp[pl->sel1_s].len == SH_TWO ? find_move(b, buf + sp[pl->sel1_s].off + (pl->kind == PERM_SPLIT_SECOND ? 1 : 0), 1, L) : NULL;
            if (!mv) continue;
            if (sl->pfx_len) memcpy(out_buf, sl->pfx, sl->pfx_len * sizeof *out_buf);
            for (size_t i = 0; i < L; i++) dst[i] = inp[mv->pi[i]];
            return *out_len = sl->pfx_len + L, true;
        }
        const MoveMap *m1 = NULL, *m2 = NULL;
        if (pl->split_sel) {
            if (pl->sel1_s >= n_have || sp[pl->sel1_s].len != SH_TWO) continue;
            m1 = find_move(b, buf + sp[pl->sel1_s].off, 1, L), m2 = find_move(b, buf + sp[pl->sel1_s].off + 1, 1, L);
        } else {
            if (pl->sel1_s >= n_have || pl->sel2_s >= n_have) continue;
            m1 = find_move(b, buf + sp[pl->sel1_s].off, sp[pl->sel1_s].len, L), m2 = find_move(b, buf + sp[pl->sel2_s].off, sp[pl->sel2_s].len, L);
        }
        if (!m1 || !m2) continue;
        if (sl->pfx_len) memcpy(out_buf, sl->pfx, sl->pfx_len * sizeof *out_buf);
        for (size_t i = 0; i < L; i++) dst[i] = inp[pl->kind == PERM_COMP_LR ? m1->pi[m2->pi[i]] : m2->pi[m1->pi[i]]];
        return *out_len = sl->pfx_len + L, true;
    }
    for (size_t a = 0; a < sc->n_alu; a++) {
        const AluBinding *ab = &sc->alu[a];
        if (ab->out_s != slot_idx || ab->op_s >= n_have || ab->a_src_s >= n_have || ab->b_src_s >= n_have) continue;
        if (sl->pfx_len >= out_cap || !sp[ab->a_src_s].len || !sp[ab->b_src_s].len) continue;
        const AlphaChart *ac = &b->alpha[ab->alpha_id];
        size_t sa = buf[sp[ab->a_src_s].off], sb = buf[sp[ab->b_src_s].off];
        if (sa >= se->kinds || sb >= se->kinds) continue;
        size_t va = ac->sym_to_val[sa], vb = ac->sym_to_val[sb]; if (va == NONE || vb == NONE) continue;
        const size_t *opn = buf + sp[ab->op_s].off; size_t opl = sp[ab->op_s].len, vc = NONE;
        if (ab->has_fixed_op) vc = sh_eval_any_op(b, ab->fixed_op, va, vb);
        else if (ab->is_composed) {
            for (size_t d = 1; d + 1 < opl && vc == NONE; d++) {
                size_t o1 = sh_find_op_by_name(b, opn, d), o2 = sh_find_op_by_name(b, opn + d + 1, opl - d - 1);
                if (o1 != NONE && o2 != NONE) vc = sh_eval_comp_op(b, ab->fixed_comp, o1, o2, va, vb);
            }
            if (vc == NONE) vc = sh_eval_any_op(b, sh_find_op_by_name(b, opn, opl), va, vb);
        } else vc = sh_eval_any_op(b, sh_find_op_by_name(b, opn, opl), va, vb);
        if (vc == NONE || vc >= ac->alpha_len) continue;
        if (sl->pfx_len) memcpy(out_buf, sl->pfx, sl->pfx_len * sizeof *out_buf);
        return out_buf[sl->pfx_len] = ac->inv[vc], *out_len = sl->pfx_len + 1, true;
    }
    return false;
}
static size_t predict_codec_call(const ShapeEngine *se, const ShapePlace *pl, CutSRState *cut_out, bool *is_echo_out, size_t *op_idx_out) {
    const ShapeBody *b = se->body;
    if (!b->bc.n_codecs || !b->n_ops) return NONE;
    const size_t *buf = sh_pl_cbuf(pl); size_t len = pl->len, cid = NONE, tid = NONE, tpos = NONE, roff = NONE;
    CutSRState st = cut_sr_classify(&b->bc, pl->prev_buf, pl->prev_len, buf, len, &cid, &tid, &tpos, &roff);
    if (cut_out) *cut_out = st;
    if (st != CUT_OPEN_TRIG && st != CUT_RESP) return NONE;
    CallForest cf;
    if (!boundary_codec_parse_fixity(&b->bc, pl->prev_buf, pl->prev_len, buf, len, cid, &cf) || cf.root == NONE) return NONE;
    const CodecEntry *ce = &b->bc.codec[cid]; const size_t *eval_buf = ce->has_paired_line ? pl->prev_buf : buf;
    Count mag = {0}; bool neg = false; const AlphaChart *ac = NULL;
    if (!eval_call_frame(b, &cf, cf.root, eval_buf, &mag, &neg, &ac) || !ac) { count_free(&mag); return NONE; }
    size_t fmt[SH_MAX_DIGITS], fl = sh_format_int_chart(ac, &mag, neg, fmt, SH_MAX_DIGITS);
    count_free(&mag);
    if (!fl) return NONE;
    if (is_echo_out) *is_echo_out = (tid != NONE && tid < ce->n_trig && ce->trig[tid].is_echo);
    if (op_idx_out) {
        *op_idx_out = NONE;
        for (size_t i = 0; i < b->n_ops; i++)
            if (b->ops[i].codec_id == cid && sh_span_eq(b->ops[i].op_name, b->ops[i].op_len, eval_buf + cf.frame[cf.root].op.off, cf.frame[cf.root].op.len))
                { *op_idx_out = i; break; }
    }
    if (st == CUT_OPEN_TRIG) return fmt[0];
    size_t rlen = len >= roff ? len - roff : 0; const size_t *resp = buf + roff;
    if (rlen < fl && sh_has_prefix(fmt, fl, resp, rlen)) return fmt[rlen];
    if (rlen == fl && sh_has_prefix(fmt, fl, resp, rlen) && ce->rec_sep != NONE) return ce->rec_sep;
    return NONE;
}
size_t sh_predict_next_sym(const ShapeEngine *se, size_t place_id, CutSRState *cut_out, bool *is_echo_out, size_t *op_idx_out) {
    if (cut_out) *cut_out = CUT_IDLE;
    if (is_echo_out) *is_echo_out = false;
    if (op_idx_out) *op_idx_out = NONE;
    const ShapeBody *b = se->body;
    if (!se->settled || place_id >= b->n_place) return NONE;
    const ShapePlace *pl = &b->place[place_id];
    size_t pred = predict_codec_call(se, pl, cut_out, is_echo_out, op_idx_out);
    if (pred != NONE) return pred;
    if (b->rec_sep != NONE && b->tok_sep != NONE && b->n_law_schemas && pl->len) {
        const size_t *buf = sh_pl_cbuf(pl); size_t len = pl->len; bool trailing = buf[len - 1] == b->tok_sep;
        ShSpan sp[SH_PLACE_BUF], ps[SH_PLACE_BUF];
        size_t nt = sh_split_tokens(buf, len, b->tok_sep, b->tok_sep, sp, SH_PLACE_BUF);
        if (nt != NONE && nt) {
            size_t nc = trailing ? nt : nt - 1, plen = trailing ? 0 : sp[nc].len, out_buf[SH_PLACE_BUF];
            const size_t *part = trailing ? NULL : buf + sp[nc].off;
            for (size_t li = 0; li < b->n_law_idx && pred == NONE; li++) {
                const ShSchema *sc = &b->schema[b->law_idx[li]];
                if (!sc->has_law || sc->first_pred_slot == NONE || nc < sc->first_pred_slot || nc > sc->n_toks || sc->n_toks > SH_PLACE_BUF) continue;
                bool match = true;
                for (size_t t = 0; t < nc && match; t++) {
                    const ShSlot *sl = &sc->slot[t]; const size_t *w = buf + sp[t].off; size_t wl = sp[t].len;
                    if (sl->is_const) match = sh_span_eq(w, wl, sl->pfx, sl->pfx_len), ps[t] = sp[t];
                    else if (sl->is_keyval) match = sh_has_prefix(w, wl, sl->pfx, sl->pfx_len), ps[t] = (ShSpan){sp[t].off + sl->pfx_len, wl >= sl->pfx_len ? wl - sl->pfx_len : 0};
                    else ps[t] = sp[t];
                }
                if (!match) continue;
                if (nc == sc->n_toks) { pred = trailing ? NONE : b->rec_sep; continue; }
                size_t fl = 0; if (!compute_slot_pred(se, sc, nc, buf, ps, nc, out_buf, SH_PLACE_BUF, &fl)) continue;
                if (trailing) { if (fl) pred = out_buf[0]; }
                else if (plen < fl && sh_has_prefix(out_buf, fl, part, plen)) pred = out_buf[plen];
                else if (plen == fl && sh_has_prefix(out_buf, fl, part, plen)) pred = nc + 1 < sc->n_toks ? b->tok_sep : b->rec_sep;
            }
        }
    }
    if (pred == NONE && b->n_tmpl && b->tmpl_sep && pl->len) {
        const size_t *buf = sh_pl_cbuf(pl); ShSpan pa[SH_PLACE_BUF], args[SH_PLACE_BUF]; bool ps[SH_PLACE_BUF];
        size_t npa = tmpl_subtok(buf, pl->len, b->tok_sep, b->tmpl_sep, se->kinds, pa, ps, SH_PLACE_BUF), out_buf[SH_PLACE_BUF];
        for (size_t ti = 0; ti < b->n_tmpl && pred == NONE && npa != NONE; ti++) {
            const TemplateLaw *tl = &b->tmpl[ti];
            if (npa < tl->n_pfx || tl->n_args > SH_PLACE_BUF) continue;
            bool ok = true;
            for (size_t q = 0, ai = 0; q < tl->n_pfx && ok; q++) {
                if (tl->is_op[q]) continue;
                if (tl->is_arg[q]) { if (ps[q]) ok = false; else args[ai++] = pa[q]; continue; }
                ok = sh_span_eq(buf + pa[q].off, pa[q].len, tl->lit[q], tl->lit_len[q]);
            }
            if (!ok) continue;
            for (size_t bi = 0; bi < tl->n_br; bi++) {
                if (!sh_span_eq(buf + pa[tl->op_idx].off, pa[tl->op_idx].len, tl->br[bi].op, tl->br[bi].op_len)) continue;
                size_t fl = 0, tst = pa[tl->n_pfx - 1].off + pa[tl->n_pfx - 1].len, tlen = pl->len >= tst ? pl->len - tst : 0;
                if (!tmpl_instantiate(&tl->br[bi], args, buf, out_buf, SH_PLACE_BUF, &fl)) continue;
                if (tlen < fl && sh_has_prefix(out_buf, fl, buf + tst, tlen)) pred = out_buf[tlen];
                else if (tlen == fl && sh_has_prefix(out_buf, fl, buf + tst, tlen)) pred = b->rec_sep;
                break;
            }
        }
    }
    return pred;
}
void sh_calibrated_tilt(const ShapeEngine *se, size_t pred, bool is_echo, size_t op_idx, size_t *tilt, size_t n_sym) {
    (void)is_echo;
    const ShapeBody *b = se->body;
    size_t carried = se->hits, missed = se->tries > se->hits ? se->tries - se->hits : 0;
    if (op_idx != NONE && op_idx < b->n_ops) {
        const CodecOpMap *op = &b->ops[op_idx];
        if (op->ev.carried || op->ev.missed) carried = op->ev.carried, missed = op->ev.missed;
        else if (op->support) carried = op->support, missed = 0;
    } else if (!carried && !missed) carried = SH_MIN_SUP;
    size_t boost = (size_t)(((FieldWide)(carried + 1) << HOLD_FRACTION) / (missed + 1));
    size_t cap = (size_t)1 << (HOLD_FRACTION + SH_FOUR);
    if (boost < SH_TWO) boost = SH_TWO;
    if (boost > cap) boost = cap;
    for (size_t x = 0; x < n_sym; x++) tilt[x] = (x == pred) ? boost : 1;
}
