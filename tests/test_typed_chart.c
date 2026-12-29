/* test_typed_chart.c: deterministic tests for src/number/typed.h and src/number/chart.{h,c}.
 * Emits ENC lines checked independently by tests/test_typed_chart.py using high-precision Decimal. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "number/chart.h"

static void check(bool ok, const char *msg) {
    if (!ok) { fprintf(stderr, "FAIL: %s\n", msg); exit(1); }
}

static void print_pair(const Pair *p) {
    if (p->back.n) {
        fputc('-', stdout);
        char buf[4096];
        size_t n = count_decimal(buf, sizeof buf, &p->back);
        check(n < sizeof buf, "decimal buffer too small");
        fputs(buf, stdout);
    } else {
        char buf[4096];
        size_t n = count_decimal(buf, sizeof buf, &p->fore);
        check(n < sizeof buf, "decimal buffer too small");
        fputs(buf, stdout);
    }
}

static void emit_enc(const char *tag, const SignedDyadic *e) {
    printf("ENC %s %zu ", tag, e->g.v);
    print_pair(&e->lo);
    fputc(' ', stdout);
    print_pair(&e->hi);
    fputc('\n', stdout);
}

static void count_pow2(Count *z, size_t e) {
    count_of(z, 1);
    Count two = {0};
    count_of(&two, 2);
    while (e) {
        if (e & 1) count_multiply(z, z, &two);
        e >>= 1;
        if (e) count_multiply(&two, &two, &two);
    }
    count_free(&two);
}

static void test_typed_layer(void) {
    /* Scalar domain wrappers */
    check(unit_count_add(unit_count(3), unit_count(4)).v == 7, "unit_count_add");
    check(mass_add(mass_of(10), mass_of(5)).v == 15, "mass_add");
    check(mass_sub_sat(mass_of(3), mass_of(9)).v == 0, "mass_sub_sat floor");
    check(mass_sub_sat(mass_of(9), mass_of(3)).v == 6, "mass_sub_sat diff");
    check(ticks_add(ticks_of(11), ticks_of(13)).v == 24, "ticks_add");
    check(index_add(index_of(2), index_of(8)).v == 10, "index_add");
    check(grain_shift_add(grain_shift(8), grain_shift(16)).v == 24, "grain_shift_add");
    check(bit_width_add(bit_width(4), bit_width(60)).v == 64, "bit_width_add");
    check(bit_mask_shl(bit_mask(1), bit_width(64)).v == 0, "bit_mask_shl overflow safe");
    check(bit_mask_shr(bit_mask(8), bit_width(64)).v == 0, "bit_mask_shr overflow safe");
    check(bit_mask_and(bit_mask_or(bit_mask(5), bit_mask(2)), bit_mask(3)).v == 3, "bit_mask ops");
    check(card_word_size(card_word_checked(65535, "fit")) == 65535, "card_word_checked");
    check(card_word_size(card_word_sat(SIZE_MAX)) == (size_t)~(word)0, "card_word_sat");

    /* GrainWord conservation including near-SIZE_MAX carry */
    GrainWord g1 = grain_of(5, 7, 10);
    GrainWord g2 = grain_of(2, 9, 10);
    GrainWord gs = grain_add(g1, g2);
    check(gs.count == 8 && gs.rest == 6 && gs.unit == 10, "grain_add carry");
    GrainWord gr = grain_release(gs, bit_width(2)); /* unit' = 40, total = 86 */
    check(gr.unit == 40 && gr.count == 2 && gr.rest == 6 && gr.unit * gr.count + gr.rest == 86, "grain_release");
    size_t big_u = SIZE_MAX - 5;
    GrainWord b1 = grain_of(1, big_u - 1, big_u);
    GrainWord b2 = grain_of(2, big_u - 2, big_u);
    GrainWord bs = grain_add(b1, b2);
    check(bs.count == 4 && bs.rest == big_u - 3 && bs.unit == big_u, "grain_add SIZE_MAX carry");

    /* AxisPair & CarriedAxis conservation */
    size_t heat = 0;
    AxisPair a = axis_add(axis_of(AXIS_FORE, 7), axis_of(AXIS_BACK, 10), &heat);
    check(a.fore == 0 && a.back == 3 && heat == 14, "axis_add heat");
    check(axis_reverse(axis_reverse(a)).back == 3, "axis_reverse involution");
    GrainWord cheat = grain_of(0, 0, 10);
    CarriedAxis ca = carried_axis_meet((CarriedAxis){.fore = grain_of(1, 3, 10), .back = grain_of(2, 1, 10)}, &cheat);
    check(ca.fore.count == 0 && ca.fore.rest == 0 && ca.back.count == 0 && ca.back.rest == 8, "carried_axis_meet diff");
    check(cheat.count == 2 && cheat.rest == 6, "carried_axis_meet heat");

    /* QuadCell Z[i] homomorphism */
    size_t hns = 0, hew = 0;
    QuadCell q1 = {.n = 3, .e = 2, .s = 0, .w = 0}; /* 2 + 3i */
    QuadCell q2 = {.n = 1, .e = 0, .s = 0, .w = 4}; /* -4 + i */
    /* (2 + 3i)(-4 + i) = (-8 - 3) + (2 - 12)i = -11 - 10i */
    QuadCell qp = quad_mul(q1, q2, &hns, &hew);
    check(qp.e == 0 && qp.w == 11 && qp.n == 0 && qp.s == 10, "quad_mul Gaussian product");
    QuadCell qt = quad_turn_ccw(quad_turn_ccw(quad_turn_ccw(quad_turn_ccw(q1))));
    check(qt.n == q1.n && qt.e == q1.e && qt.s == q1.s && qt.w == q1.w, "quad_turn_ccw^4");

    /* DyadicEnc64 + chart64_log2_add_tail */
    DyadicEnc64 e_hi = dyadic64_exact(20 << 4, grain_shift(4)); /* 20.0 */
    DyadicEnc64 e_lo = dyadic64_exact(1 << 4, grain_shift(4));  /* 1.0, gap = 19 >= 8+1 */
    DyadicEnc64 tail = {0};
    check(chart64_log2_add_tail(e_hi, e_lo, grain_shift(8), &tail), "tail cutoff triggers");
    check(tail.lo == (20u << 8) && tail.hi == (20u << 8) + 1u, "tail cutoff 1-ULP enclosure");
    check(!chart64_log2_add_tail(e_hi, dyadic64_exact(18 << 4, grain_shift(4)), grain_shift(8), &tail), "tail cutoff rejects narrow gap");
    check(dyadic64_order(dyadic64_exact(5, grain_shift(1)), dyadic64_exact(11, grain_shift(2))) == ENC_BELOW, "dyadic64_order below");
    check(dyadic64_order(dyadic64_exact(5, grain_shift(1)), dyadic64_exact(10, grain_shift(2))) == ENC_OVERLAP, "dyadic64_order overlap");
    check(dyadic64_order(dyadic64_exact(1, grain_shift(1)), dyadic64_exact(1, grain_shift(80))) == ENC_OVERLAP, "dyadic64_order huge shift");

    /* BitChainView 2-bit turn codec */
    LimbWord raw[1] = {limb_word((span)0xE4)}; /* 11 10 01 00 -> N, E, S, W */
    BitChainView cv = {.limbs = raw, .len = bit_width(8)};
    check(bitchain_quad(cv, 0) == QUAD_N && bitchain_quad(cv, 1) == QUAD_E &&
          bitchain_quad(cv, 2) == QUAD_S && bitchain_quad(cv, 3) == QUAD_W, "bitchain_quad");

    /* number.h bool API */
    Count c = {0};
    count_of(&c, 0x25);
    check(count_bit(&c, 0) && !count_bit(&c, 1) && count_bit(&c, 2) && count_bit(&c, 5) && !count_bit(&c, 99), "count_bit bool");
    count_free(&c);
    size_t m_ok[] = {3, 5, 7}, m_bad[] = {6, 9};
    check(residues_coprime(m_ok, 3) && !residues_coprime(m_bad, 2), "residues_coprime bool");
}

static void emit_ratio_log2(const char *tag, const Count *p, const Count *q, size_t g) {
    SignedDyadic e = {0};
    chart_log2_ratio(&e, p, q, grain_shift(g));
    emit_enc(tag, &e);
    signed_dyadic_free(&e);
}

static void test_chart_soundness_and_ziv(void) {
    /* 1. ln(2) across dynamic grains */
    size_t grains[] = {8, 16, 32, 64, 128, 256};
    for (size_t i = 0; i < sizeof grains / sizeof *grains; i++) {
        SignedDyadic l2 = {0};
        char tag[64];
        snprintf(tag, sizeof tag, "ln2_g%zu", grains[i]);
        chart_ln2(&l2, grain_shift(grains[i]));
        emit_enc(tag, &l2);
        signed_dyadic_free(&l2);
    }

    /* 2. ln_unit on [1, 2] */
    Count p = {0}, q = {0}, p2 = {0}, q2 = {0};
    SignedDyadic e = {0};
    count_of(&p, 1), count_of(&q, 1);
    chart_ln_unit(&e, &p, &q, grain_shift(64));
    check(!e.lo.fore.n && !e.lo.back.n && !e.hi.fore.n && !e.hi.back.n, "ln(1) exact 0");
    signed_dyadic_free(&e);

    count_of(&p, 3), count_of(&q, 2);
    chart_ln_unit(&e, &p, &q, grain_shift(64));
    emit_enc("ln_3_2_g64", &e);
    signed_dyadic_free(&e);

    count_of(&p, 1000001), count_of(&q, 1000000);
    chart_ln_unit(&e, &p, &q, grain_shift(64));
    emit_enc("ln_near1_g64", &e);
    signed_dyadic_free(&e);

    /* 3. log2_ratio: exact powers, near-1, tiny, huge */
    count_of(&p, 8), count_of(&q, 1);
    chart_log2_ratio(&e, &p, &q, grain_shift(16));
    check(e.lo.fore.n == 1 && e.lo.fore.limb[0] == (3u << 16) && e.hi.fore.limb[0] == (3u << 16), "log2(8) exact 3");
    signed_dyadic_free(&e);

    count_of(&p, 1), count_of(&q, 1024);
    chart_log2_ratio(&e, &p, &q, grain_shift(16));
    check(e.lo.back.n == 1 && e.lo.back.limb[0] == (10u << 16) && e.hi.back.limb[0] == (10u << 16), "log2(1/1024) exact -10");
    signed_dyadic_free(&e);

    count_pow2(&p, 100), count_of(&q, 1);
    emit_ratio_log2("log2_pow2_100", &p, &q, 32);
    count_of(&p, 1), count_pow2(&q, 100);
    emit_ratio_log2("log2_pow2_neg100", &p, &q, 32);

    count_of(&p, 3), count_of(&q, 7);
    emit_ratio_log2("log2_3_7_g64", &p, &q, 64);
    count_of(&p, 7), count_of(&q, 3);
    emit_ratio_log2("log2_7_3_g64", &p, &q, 64);
    count_of(&p, 1000001), count_of(&q, 1000000);
    emit_ratio_log2("log2_near1_g64", &p, &q, 64);

    /* (2^80 + 1) / 2^80 */
    count_pow2(&q, 80);
    count_copy(&p, &q);
    count_add_small(&p, 1);
    emit_ratio_log2("log2_2p80p1_g128", &p, &q, 128);

    /* 2^200 / 3 and 3 / 2^200 */
    count_pow2(&p, 200), count_of(&q, 3);
    emit_ratio_log2("log2_2p200_3_g64", &p, &q, 64);
    emit_ratio_log2("log2_3_2p200_g64", &q, &p, 64);

    /* 4. Telescoping & symmetry: log2(3/5) + log2(5/7) overlaps log2(3/7); log2(p/q) + log2(q/p) overlaps 0 */
    SignedDyadic a = {0}, b = {0}, ab = {0}, c = {0}, z = {0};
    Pair pz = {0};
    signed_dyadic_point(&z, &pz, grain_shift(64));
    count_of(&p, 3), count_of(&q, 5);
    chart_log2_ratio(&a, &p, &q, grain_shift(64));
    count_of(&p2, 5), count_of(&q2, 7);
    chart_log2_ratio(&b, &p2, &q2, grain_shift(64));
    signed_dyadic_add(&ab, &a, &b, grain_shift(64));
    count_of(&p, 3), count_of(&q, 7);
    chart_log2_ratio(&c, &p, &q, grain_shift(64));
    check(signed_dyadic_order(&ab, &c) == ENC_OVERLAP, "log2 telescoping");
    chart_log2_ratio(&b, &q, &p, grain_shift(64));
    signed_dyadic_add(&ab, &a, &b, grain_shift(64)); /* reuse */
    signed_dyadic_free(&a);
    count_of(&p, 3), count_of(&q, 7);
    chart_log2_ratio(&a, &p, &q, grain_shift(64));
    signed_dyadic_add(&ab, &a, &b, grain_shift(64));
    check(signed_dyadic_order(&ab, &z) == ENC_OVERLAP, "log2 inverse cancels to 0");
    signed_dyadic_free(&a), signed_dyadic_free(&b), signed_dyadic_free(&ab), signed_dyadic_free(&c);

    /* 5. exp_unit & pow2_neg (including zero-cliff extreme positive x = 1000!) */
    Pair xp = {0};
    SignedDyadic sx = {0};
    count_of(&xp.fore, 1);
    signed_dyadic_point(&sx, &xp, grain_shift(0));
    chart_exp_unit(&e, &sx, grain_shift(64));
    emit_enc("exp_1_g64", &e);
    signed_dyadic_free(&e);

    signed_dyadic_neg(&sx, &sx);
    chart_exp_unit(&e, &sx, grain_shift(64));
    emit_enc("exp_neg1_g64", &e);
    signed_dyadic_free(&e), signed_dyadic_free(&sx), pair_free(&xp);

    /* 2^(-1000) at g=16 (fast sound [0, 2^-16]) and g=1024 (strictly positive enclosure!) */
    count_of(&xp.fore, 1000);
    signed_dyadic_point(&sx, &xp, grain_shift(0));
    chart_pow2_neg(&e, &sx, grain_shift(16));
    check(!e.lo.fore.n && !e.lo.back.n && e.hi.fore.n == 1 && e.hi.fore.limb[0] == 1, "2^-1000 @ g=16 is [0, 2^-16]");
    signed_dyadic_free(&e);
    chart_pow2_neg(&e, &sx, grain_shift(1024));
    check(e.lo.fore.n > 0 && e.hi.fore.n > 0, "2^-1000 @ g=1024 strictly positive (no cliff)");
    signed_dyadic_free(&e), signed_dyadic_free(&sx), pair_free(&xp);

    /* 2^(-(-5/4)) = 2^(5/4) */
    count_of(&xp.back, 5);
    signed_dyadic_point(&sx, &xp, grain_shift(2));
    chart_pow2_neg(&e, &sx, grain_shift(64));
    emit_enc("pow2_5_4_g64", &e);
    signed_dyadic_free(&e), signed_dyadic_free(&sx), pair_free(&xp);

    /* 6. Round-trip: 2^(-log2(p/q)) encloses q/p */
    const unsigned long rcases[][2] = {{3, 7}, {7, 3}, {1, 1000000}, {1000000, 1}, {13, 17}};
    for (size_t i = 0; i < sizeof rcases / sizeof *rcases; i++) {
        SignedDyadic l = {0}, rt = {0};
        count_of(&p, rcases[i][0]), count_of(&q, rcases[i][1]);
        chart_log2_ratio(&l, &p, &q, grain_shift(64));
        chart_pow2_neg(&rt, &l, grain_shift(32));
        /* Target q/p enclosed at grain 32 */
        Count qS = {0}, lo_t = {0}, hi_t = {0}, rem = {0};
        count_of(&qS, 1);
        /* Build q * 2^32 / p */
        Count two32 = {0};
        count_pow2(&two32, 32);
        count_multiply(&qS, &q, &two32);
        count_divide(&lo_t, &rem, &qS, &p);
        count_copy(&hi_t, &lo_t);
        if (rem.n) count_add_small(&hi_t, 1);
        SignedDyadic target = {0};
        count_copy(&target.lo.fore, &lo_t);
        count_copy(&target.hi.fore, &hi_t);
        target.g = grain_shift(32);
        check(signed_dyadic_order(&rt, &target) == ENC_OVERLAP, "round-trip 2^(-log2(p/q)) == q/p");
        signed_dyadic_free(&l), signed_dyadic_free(&rt), signed_dyadic_free(&target);
        count_free(&qS), count_free(&lo_t), count_free(&hi_t), count_free(&rem), count_free(&two32);
    }

    /* 7. chart_log2_add: both full carry and tail shortcut */
    SignedDyadic la = {0}, lb = {0}, ls = {0}, ls2 = {0};
    count_of(&p, 3), count_of(&q, 1);
    chart_log2_ratio(&la, &p, &q, grain_shift(64));
    count_of(&p, 5), count_of(&q, 1);
    chart_log2_ratio(&lb, &p, &q, grain_shift(64));
    chart_log2_add(&ls, &la, &lb, grain_shift(48));
    emit_enc("log2add_3_5_g48", &ls); /* should enclose log2(8) = 3! */
    chart_log2_add(&ls2, &lb, &la, grain_shift(48));
    check(signed_dyadic_order(&ls, &ls2) == ENC_OVERLAP, "log2_add commutative");
    signed_dyadic_free(&la), signed_dyadic_free(&lb), signed_dyadic_free(&ls), signed_dyadic_free(&ls2);

    count_of(&xp.fore, 200);
    signed_dyadic_point(&la, &xp, grain_shift(0));
    pair_free(&xp);
    count_of(&xp.fore, 1);
    signed_dyadic_point(&lb, &xp, grain_shift(0));
    pair_free(&xp);
    chart_log2_add(&ls, &la, &lb, grain_shift(64));
    emit_enc("log2add_tail_g64", &ls); /* log2(2^200 + 2^1) */
    signed_dyadic_free(&la), signed_dyadic_free(&lb), signed_dyadic_free(&ls);

    /* 8. Ziv cut refinement: close rationals (2^100 + 1)/2^100 vs (2^100 + 2)/2^100 */
    count_pow2(&q, 100);
    count_copy(&p, &q);
    count_add_small(&p, 1);
    count_copy(&p2, &q);
    count_add_small(&p2, 2);
    GrainShift used = grain_shift(0);
    EncOrder ord = chart_ziv_log2_cmp(&p, &q, &p2, &q, grain_shift(8), grain_shift(256), &used);
    check(ord == ENC_BELOW && used.v > 64, "Ziv separates (2^100+1)/2^100 < (2^100+2)/2^100");
    printf("ZIV close_pair ord=BELOW used_g=%zu\n", used.v);

    /* Equal rationals must stay ENC_OVERLAP at max_g */
    count_of(&p, 3), count_of(&q, 5), count_of(&p2, 6), count_of(&q2, 10);
    ord = chart_ziv_log2_cmp(&p, &q, &p2, &q2, grain_shift(8), grain_shift(64), &used);
    check(ord == ENC_OVERLAP && used.v == 64, "Ziv reports ENC_OVERLAP for equal rationals");
    printf("ZIV equal_pair ord=OVERLAP used_g=%zu\n", used.v);

    /* Cut separation for log2(3/2) vs 0.5849625 (exact dyadic) */
    count_of(&p, 3), count_of(&q, 2);
    count_of(&xp.fore, 5849625);
    /* Build 5849625 / 10000000 as a dyadic cut at g = 40 via chart_log2_ratio? No, compare against 1/2! */
    pair_free(&xp);
    count_of(&xp.fore, 1);
    signed_dyadic_point(&sx, &xp, grain_shift(1)); /* 1/2 */
    ord = chart_ziv_log2_cut(&p, &q, &sx, grain_shift(1), grain_shift(64), &used);
    check(ord == ENC_ABOVE, "Ziv log2(3/2) > 1/2");
    printf("ZIV log2_3_2_vs_half ord=ABOVE used_g=%zu\n", used.v);
    signed_dyadic_free(&sx), pair_free(&xp);

    signed_dyadic_free(&z), pair_free(&pz);
    count_free(&p), count_free(&q), count_free(&p2), count_free(&q2);
}

int main(void) {
    test_typed_layer();
    test_chart_soundness_and_ziv();
    puts("TEST_TYPED_CHART ok");
    return 0;
}
