/* chart.c: arbitrary-precision outward dyadic enclosures and Ziv cut refinement.
 * Implements ConstantNavigators.lean (atanh log, Taylor exp), LogChartEnclosure.lean
 * (log2Add, log2_ln_crossing), and DynamicPrecision.lean (Ziv widening). */
#include "number/chart.h"

#include <stdckdint.h>

static size_t two_val(void)   { return (size_t)1 << 1; }
static size_t three_val(void) { return two_val() | (size_t)1; }
static size_t four_val(void)  { return two_val() << 1; }
static size_t pad_bits(size_t g) {
    size_t extra = four_val() << 1; /* 8 guard bits */
    size_t w = (size_t)1;
    while ((g >> w) != 0) w++;
    size_t r;
    if (ckd_add(&r, g, extra) || ckd_add(&r, r, w)) refuse("chart working grain overflow");
    return r;
}

static void count_shl(Count *z, const Count *x, size_t k) {
    if (!x->n) { count_of(z, 0); return; }
    if (!k) { count_copy(z, x); return; }
    Count p = {0}, r = {0};
    count_of(&p, 1);
    /* Build 2^k via repeated squaring so shifts never touch raw limb internals. */
    Count base = {0};
    count_of(&base, two_val());
    while (k) {
        if (k & 1) count_multiply(&p, &p, &base);
        k >>= 1;
        if (k) count_multiply(&base, &base, &base);
    }
    count_multiply(&r, x, &p);
    count_free(&p), count_free(&base);
    count_copy(z, &r), count_free(&r);
}

/* z = floor(x / 2^k); if rem_nonzero != NULL, sets whether discarded bits were nonzero. */
static void count_shr_rem(Count *z, bool *rem_nonzero, const Count *x, size_t k) {
    if (!k) {
        count_copy(z, x);
        if (rem_nonzero) *rem_nonzero = false;
        return;
    }
    Count q = {0}, r = {0};
    count_release(&q, &r, x, k);
    if (rem_nonzero) *rem_nonzero = (r.n != 0);
    count_copy(z, &q);
    count_free(&q), count_free(&r);
}

/* Outward floor/ceil of num / den (den > 0). */
static void count_div_floor_ceil(Count *lo, Count *hi, const Count *num, const Count *den) {
    Count q = {0}, r = {0};
    count_divide(&q, &r, num, den);
    if (lo) count_copy(lo, &q);
    if (hi) {
        count_copy(hi, &q);
        if (r.n) count_add_small(hi, 1);
    }
    count_free(&q), count_free(&r);
}

/* Reduced opposing-pole Pair helpers (zero sign bit). */
static void pair_reduce(Pair *p) { Count heat = {0}; pair_meet(p, &heat), count_free(&heat); }
static void pair_copy(Pair *dst, const Pair *src) { count_copy(&dst->fore, &src->fore), count_copy(&dst->back, &src->back), pair_reduce(dst); }
static void pair_flip(Pair *dst, const Pair *src) { Pair t = {0}; count_copy(&t.fore, &src->back), count_copy(&t.back, &src->fore), pair_reduce(&t), pair_free(dst), *dst = t; }
static void pair_zero(Pair *dst) { count_of(&dst->fore, 0), count_of(&dst->back, 0); }
static void pair_sum(Pair *dst, const Pair *a, const Pair *b) { Pair t = {0}; count_add(&t.fore, &a->fore, &b->fore), count_add(&t.back, &a->back, &b->back), pair_reduce(&t), pair_free(dst), *dst = t; }
static void pair_diff(Pair *dst, const Pair *a, const Pair *b) { Pair nb = {0}; pair_flip(&nb, b), pair_sum(dst, a, &nb), pair_free(&nb); }
static void pair_shl(Pair *dst, const Pair *src, size_t k) { Pair t = {0}; count_shl(&t.fore, &src->fore, k), count_shl(&t.back, &src->back, k), pair_reduce(&t), pair_free(dst), *dst = t; }
static Way pair_cmp(const Pair *a, const Pair *b);
Way chart_pair_order(const Pair *a, const Pair *b) { return pair_cmp(a, b); }
static Way pair_cmp(const Pair *a, const Pair *b) {
    Count lhs = {0}, rhs = {0}; count_add(&lhs, &a->fore, &b->back), count_add(&rhs, &b->fore, &a->back);
    Way w = count_order(&lhs, &rhs); count_free(&lhs), count_free(&rhs); return w;
}
/* Outward shift right by d bits: floor toward -inf when round_up == false, ceil toward +inf when true. */
static void pair_shr_out(Pair *dst, const Pair *src, size_t d, bool round_up) {
    Pair t = {0}; pair_copy(&t, src); bool rem = false;
    if (t.fore.n) { count_shr_rem(&t.fore, &rem, &t.fore, d); if (round_up && rem) count_add_small(&t.fore, 1); }
    else if (t.back.n) { count_shr_rem(&t.back, &rem, &t.back, d); if (!round_up && rem) count_add_small(&t.back, 1); }
    pair_reduce(&t), pair_free(dst), *dst = t;
}
static void pair_scale_grain(Pair *dst, const Pair *src, size_t from_g, size_t to_g, bool round_up) {
    if (to_g >= from_g) pair_shl(dst, src, to_g - from_g); else pair_shr_out(dst, src, from_g - to_g, round_up);
}
void signed_dyadic_free(SignedDyadic *x) { pair_free(&x->lo), pair_free(&x->hi), x->g = grain_shift(0); }
void signed_dyadic_copy(SignedDyadic *dst, const SignedDyadic *src) { if (dst != src) pair_copy(&dst->lo, &src->lo), pair_copy(&dst->hi, &src->hi), dst->g = src->g; }
void signed_dyadic_point(SignedDyadic *out, const Pair *p, GrainShift g) { pair_copy(&out->lo, p), pair_copy(&out->hi, p), out->g = g; }
void signed_dyadic_neg(SignedDyadic *out, const SignedDyadic *x) { SignedDyadic t = {.g = x->g}; pair_flip(&t.lo, &x->hi), pair_flip(&t.hi, &x->lo), signed_dyadic_free(out), *out = t; }
void signed_dyadic_coarsen(SignedDyadic *out, const SignedDyadic *x, GrainShift target) {
    SignedDyadic t = {0};
    if (target.v >= x->g.v) signed_dyadic_copy(&t, x);
    else { size_t d = x->g.v - target.v; pair_shr_out(&t.lo, &x->lo, d, false), pair_shr_out(&t.hi, &x->hi, d, true), t.g = target; }
    signed_dyadic_free(out), *out = t;
}
EncOrder signed_dyadic_order(const SignedDyadic *a, const SignedDyadic *b) {
    size_t gmax = a->g.v > b->g.v ? a->g.v : b->g.v; Pair alo = {0}, ahi = {0}, blo = {0}, bhi = {0};
    pair_shl(&alo, &a->lo, gmax - a->g.v), pair_shl(&ahi, &a->hi, gmax - a->g.v), pair_shl(&blo, &b->lo, gmax - b->g.v), pair_shl(&bhi, &b->hi, gmax - b->g.v);
    EncOrder res = pair_cmp(&ahi, &blo) == BELOW ? ENC_BELOW : (pair_cmp(&alo, &bhi) == ABOVE ? ENC_ABOVE : ENC_OVERLAP);
    pair_free(&alo), pair_free(&ahi), pair_free(&blo), pair_free(&bhi); return res;
}
void signed_dyadic_add(SignedDyadic *out, const SignedDyadic *a, const SignedDyadic *b, GrainShift g) {
    size_t gmax = a->g.v > b->g.v ? a->g.v : b->g.v; Pair alo = {0}, ahi = {0}, blo = {0}, bhi = {0}, slo = {0}, shi = {0};
    pair_shl(&alo, &a->lo, gmax - a->g.v), pair_shl(&ahi, &a->hi, gmax - a->g.v), pair_shl(&blo, &b->lo, gmax - b->g.v), pair_shl(&bhi, &b->hi, gmax - b->g.v);
    pair_sum(&slo, &alo, &blo), pair_sum(&shi, &ahi, &bhi);
    SignedDyadic t = {.lo = slo, .hi = shi, .g = grain_shift(gmax)}; signed_dyadic_coarsen(&t, &t, g);
    pair_free(&alo), pair_free(&ahi), pair_free(&blo), pair_free(&bhi), signed_dyadic_free(out), *out = t;
}
void signed_dyadic_sub(SignedDyadic *out, const SignedDyadic *a, const SignedDyadic *b, GrainShift g) {
    SignedDyadic nb = {0}; signed_dyadic_neg(&nb, b), signed_dyadic_add(out, a, &nb, g), signed_dyadic_free(&nb);
}

/* Certified atanh series for ln(num / den) on 1 <= num / den <= 2 (ConstantNavigators.log_unit_enclosure). */
void chart_ln_unit(SignedDyadic *out, const Count *num, const Count *den, GrainShift g) {
    if (!den->n || count_order(num, den) == BELOW) refuse("chart_ln_unit: ratio below 1");
    Count twice_den = {0};
    count_shl(&twice_den, den, 1);
    if (count_order(num, &twice_den) == ABOVE) { count_free(&twice_den); refuse("chart_ln_unit: ratio above 2"); }
    count_free(&twice_den);
    if (count_order(num, den) == SAME) {
        Pair z = {0};
        pair_zero(&z);
        SignedDyadic res = {0};
        signed_dyadic_point(&res, &z, g);
        pair_free(&z);
        signed_dyadic_free(out);
        *out = res;
        return;
    }
    size_t G = pad_bits(g.v);
    Count a = {0}, b = {0}, a2 = {0}, b2 = {0}, aG = {0};
    Way way;
    count_difference(&a, &way, num, den);
    count_add(&b, num, den);
    count_multiply(&a2, &a, &a);
    count_multiply(&b2, &b, &b);
    count_shl(&aG, &a, G);

    Count p_lo = {0}, p_hi = {0}, sum_lo = {0}, sum_hi = {0};
    count_div_floor_ceil(&p_lo, &p_hi, &aG, &b);

    Count rem_num = {0}, pow3 = {0}, c_three = {0}, c_four = {0};
    count_of(&c_three, three_val());
    count_of(&c_four, four_val());
    count_of(&rem_num, three_val() * three_val()); /* 9 */
    count_shl(&rem_num, &rem_num, G);
    count_of(&pow3, three_val()); /* 3^(2k+1) */

    size_t k = 0;
    for (;;) {
        size_t odd = (k << 1) + 1;
        Count d = {0}, num_lo = {0}, num_hi = {0}, t_lo = {0}, t_hi = {0};
        count_of(&d, odd);
        count_shl(&num_lo, &p_lo, 1);
        count_shl(&num_hi, &p_hi, 1);
        count_div_floor_ceil(&t_lo, NULL, &num_lo, &d);
        count_div_floor_ceil(NULL, &t_hi, &num_hi, &d);
        count_add(&sum_lo, &sum_lo, &t_lo);
        count_add(&sum_hi, &sum_hi, &t_hi);
        count_free(&num_lo), count_free(&num_hi), count_free(&t_lo), count_free(&t_hi);

        k++;
        size_t next_odd = (k << 1) + 1;
        Count next_d = {0}, rem_den = {0};
        count_of(&next_d, next_odd);
        count_multiply(&pow3, &pow3, &c_three);
        count_multiply(&pow3, &pow3, &c_three);
        count_multiply(&rem_den, &c_four, &next_d);
        count_multiply(&rem_den, &rem_den, &pow3);
        bool done = count_order(&rem_den, &rem_num) != BELOW;
        count_free(&d), count_free(&next_d);
        if (done) {
            /* Tail <= 9 / (4 * (2k+1) * 3^(2k+1)) <= 2^(-G) */
            count_add_small(&sum_hi, 1);
            count_free(&rem_den);
            break;
        }
        count_free(&rem_den);

        Count next_lo_num = {0}, next_hi_num = {0};
        count_multiply(&next_lo_num, &p_lo, &a2);
        count_multiply(&next_hi_num, &p_hi, &a2);
        count_div_floor_ceil(&p_lo, NULL, &next_lo_num, &b2);
        count_div_floor_ceil(NULL, &p_hi, &next_hi_num, &b2);
        count_free(&next_lo_num), count_free(&next_hi_num);
    }

    SignedDyadic work = {0};
    count_copy(&work.lo.fore, &sum_lo);
    count_copy(&work.hi.fore, &sum_hi);
    work.g = grain_shift(G);
    signed_dyadic_coarsen(&work, &work, g);

    count_free(&a), count_free(&b), count_free(&a2), count_free(&b2), count_free(&aG);
    count_free(&p_lo), count_free(&p_hi), count_free(&sum_lo), count_free(&sum_hi);
    count_free(&rem_num), count_free(&pow3), count_free(&c_three), count_free(&c_four);
    signed_dyadic_free(out);
    *out = work;
}

void chart_ln2(SignedDyadic *out, GrainShift g) {
    Count two = {0}, one = {0};
    count_of(&two, two_val());
    count_of(&one, 1);
    chart_ln_unit(out, &two, &one, g);
    count_free(&two), count_free(&one);
}

/* Exact binary reduction p/q = 2^k * (num/den) with den <= num < 2*den, then log2(p/q) = k + ln(num/den)/ln(2). */
void chart_log2_ratio(SignedDyadic *out, const Count *p, const Count *q, GrainShift g) {
    if (!p->n || !q->n) refuse("chart_log2_ratio: zero operand");
    size_t wp = count_width(p), wq = count_width(q);
    Pair k_pair = {0};
    Count num = {0}, den = {0};
    if (wp > wq) {
        size_t d = wp - wq;
        Count qd = {0};
        count_shl(&qd, q, d);
        if (count_order(p, &qd) != BELOW) {
            count_of(&k_pair.fore, d);
            count_copy(&num, p);
            count_copy(&den, &qd);
        } else {
            count_of(&k_pair.fore, d - 1);
            count_copy(&num, p);
            count_shl(&den, q, d - 1);
        }
        count_free(&qd);
    } else if (wp == wq) {
        if (count_order(p, q) != BELOW) {
            pair_zero(&k_pair);
            count_copy(&num, p);
            count_copy(&den, q);
        } else {
            count_of(&k_pair.back, 1);
            count_shl(&num, p, 1);
            count_copy(&den, q);
        }
    } else {
        size_t d = wq - wp;
        Count pd = {0};
        count_shl(&pd, p, d);
        if (count_order(&pd, q) != BELOW) {
            count_of(&k_pair.back, d);
            count_copy(&num, &pd);
            count_copy(&den, q);
        } else {
            count_of(&k_pair.back, d + 1);
            count_shl(&num, p, d + 1);
            count_copy(&den, q);
        }
        count_free(&pd);
    }
    pair_reduce(&k_pair);

    if (count_order(&num, &den) == SAME) {
        Pair ks = {0};
        pair_shl(&ks, &k_pair, g.v);
        SignedDyadic res = {0};
        signed_dyadic_point(&res, &ks, g);
        pair_free(&ks), pair_free(&k_pair), count_free(&num), count_free(&den);
        signed_dyadic_free(out);
        *out = res;
        return;
    }

    size_t G = pad_bits(g.v);
    SignedDyadic lnr = {0}, l2 = {0};
    chart_ln_unit(&lnr, &num, &den, grain_shift(G));
    chart_ln2(&l2, grain_shift(G));

    Count flo_num = {0}, fhi_num = {0}, flo = {0}, fhi = {0};
    count_shl(&flo_num, &lnr.lo.fore, G);
    count_shl(&fhi_num, &lnr.hi.fore, G);
    count_div_floor_ceil(&flo, NULL, &flo_num, &l2.hi.fore);
    count_div_floor_ceil(NULL, &fhi, &fhi_num, &l2.lo.fore);

    Pair kG = {0}, plo = {0}, phi = {0}, flo_p = {0}, fhi_p = {0};
    pair_shl(&kG, &k_pair, G);
    count_copy(&flo_p.fore, &flo);
    count_copy(&fhi_p.fore, &fhi);
    pair_sum(&plo, &kG, &flo_p);
    pair_sum(&phi, &kG, &fhi_p);

    SignedDyadic res = {.lo = plo, .hi = phi, .g = grain_shift(G)};
    signed_dyadic_coarsen(&res, &res, g);

    count_free(&num), count_free(&den), count_free(&flo_num), count_free(&fhi_num);
    count_free(&flo), count_free(&fhi);
    pair_free(&k_pair), pair_free(&kG), pair_free(&flo_p), pair_free(&fhi_p);
    signed_dyadic_free(&lnr), signed_dyadic_free(&l2);
    signed_dyadic_free(out);
    *out = res;
}

/* Certified Taylor enclosure for exp(p / 2^gp) with |p / 2^gp| <= 1 (ConstantNavigators.exp_mem_enclosure). */
static void exp_point_unit(Pair *lo_out, Pair *hi_out, const Pair *p, size_t gp, size_t G) {
    Count oneG = {0};
    count_of(&oneG, 1);
    count_shl(&oneG, &oneG, G);

    bool neg = (p->back.n != 0);
    const Count *m = neg ? &p->back : &p->fore;
    Count pow2_gp = {0};
    count_of(&pow2_gp, 1);
    count_shl(&pow2_gp, &pow2_gp, gp);
    if (count_order(m, &pow2_gp) == ABOVE) {
        count_free(&oneG), count_free(&pow2_gp);
        refuse("chart_exp_unit: argument outside [-1, 1]");
    }
    count_free(&pow2_gp);

    if (!m->n) {
        if (lo_out) { pair_zero(lo_out); count_copy(&lo_out->fore, &oneG); }
        if (hi_out) { pair_zero(hi_out); count_copy(&hi_out->fore, &oneG); }
        count_free(&oneG);
        return;
    }

    Pair sum_lo = {0}, sum_hi = {0};
    count_copy(&sum_lo.fore, &oneG);
    count_copy(&sum_hi.fore, &oneG);

    Count t_lo = {0}, t_hi = {0}, fact = {0};
    count_copy(&t_lo, &oneG);
    count_copy(&t_hi, &oneG);
    count_of(&fact, 1);

    size_t n = 1;
    for (;;) {
        Count c_n = {0}, lo_num = {0}, hi_num = {0}, lo_sh = {0}, hi_sh = {0};
        count_of(&c_n, n);
        count_multiply(&lo_num, &t_lo, m);
        count_multiply(&hi_num, &t_hi, m);
        count_shr_rem(&lo_sh, NULL, &lo_num, gp);
        bool rem = false;
        count_shr_rem(&hi_sh, &rem, &hi_num, gp);
        if (rem) count_add_small(&hi_sh, 1);
        count_div_floor_ceil(&t_lo, NULL, &lo_sh, &c_n);
        count_div_floor_ceil(NULL, &t_hi, &hi_sh, &c_n);
        count_free(&lo_num), count_free(&hi_num), count_free(&lo_sh), count_free(&hi_sh);

        Pair ptl = {0}, pth = {0};
        count_copy(&ptl.fore, &t_lo);
        count_copy(&pth.fore, &t_hi);
        if (neg && (n & 1)) {
            pair_diff(&sum_lo, &sum_lo, &pth);
            pair_diff(&sum_hi, &sum_hi, &ptl);
        } else {
            pair_sum(&sum_lo, &sum_lo, &ptl);
            pair_sum(&sum_hi, &sum_hi, &pth);
        }
        pair_free(&ptl), pair_free(&pth);

        count_multiply(&fact, &fact, &c_n);
        n++;
        /* ConstantNavigators.expRemainder(|x| <= 1, n) <= (n + 1) / (n! * n) */
        Count rhs = {0}, lhs = {0}, c_n_cur = {0}, c_np1 = {0};
        count_of(&c_n_cur, n);
        count_of(&c_np1, n + 1);
        count_multiply(&lhs, &fact, &c_n_cur);
        count_multiply(&rhs, &oneG, &c_np1);
        bool done = count_order(&lhs, &rhs) != BELOW;
        count_free(&c_n), count_free(&rhs), count_free(&lhs), count_free(&c_n_cur), count_free(&c_np1);
        if (done) {
            Pair eps = {0};
            count_of(&eps.fore, 1);
            pair_diff(&sum_lo, &sum_lo, &eps);
            pair_sum(&sum_hi, &sum_hi, &eps);
            pair_free(&eps);
            break;
        }
    }

    if (sum_lo.back.n) pair_zero(&sum_lo); /* exp(x) > 0 always */
    if (!neg && count_order(&sum_lo.fore, &oneG) == BELOW) {
        pair_zero(&sum_lo);
        count_copy(&sum_lo.fore, &oneG);
    }

    if (lo_out) { pair_free(lo_out); *lo_out = sum_lo; } else pair_free(&sum_lo);
    if (hi_out) { pair_free(hi_out); *hi_out = sum_hi; } else pair_free(&sum_hi);
    count_free(&oneG), count_free(&t_lo), count_free(&t_hi), count_free(&fact);
}

void chart_exp_unit(SignedDyadic *out, const SignedDyadic *x, GrainShift g) {
    size_t G = pad_bits(g.v);
    Pair lo = {0}, hi = {0};
    if (pair_cmp(&x->lo, &x->hi) == SAME) {
        exp_point_unit(&lo, &hi, &x->lo, x->g.v, G);
    } else {
        /* exp is strictly increasing: lower bound from x.lo, upper bound from x.hi. */
        exp_point_unit(&lo, NULL, &x->lo, x->g.v, G);
        exp_point_unit(NULL, &hi, &x->hi, x->g.v, G);
    }
    SignedDyadic work = {.lo = lo, .hi = hi, .g = grain_shift(G)};
    signed_dyadic_coarsen(&work, &work, g);
    signed_dyadic_free(out);
    *out = work;
}

/* Compute exact floor(p / 2^gp) = k_pair and exact remainder f_num / 2^gp with 0 <= f_num < 2^gp. */
static void pair_floor_frac(Pair *k_out, Count *f_num, const Pair *p, size_t gp) {
    Pair r = {0};
    pair_copy(&r, p);
    pair_zero(k_out);
    count_of(f_num, 0);
    if (!gp) {
        pair_copy(k_out, &r);
        pair_free(&r);
        return;
    }
    Count q = {0}, rem = {0};
    if (r.back.n) {
        count_release(&q, &rem, &r.back, gp);
        if (rem.n) {
            count_add_small(&q, 1);
            Count pow2 = {0};
            Way way;
            count_of(&pow2, 1);
            count_shl(&pow2, &pow2, gp);
            count_difference(f_num, &way, &pow2, &rem);
            count_free(&pow2);
        }
        count_copy(&k_out->back, &q);
    } else {
        count_release(&q, &rem, &r.fore, gp);
        count_copy(&k_out->fore, &q);
        count_copy(f_num, &rem);
    }
    pair_reduce(k_out);
    count_free(&q), count_free(&rem), pair_free(&r);
}

/* Bound 2^(-p / 2^gp) at grain g (single exact dyadic point). */
static void pow2_neg_point(Pair *lo_out, Pair *hi_out, const Pair *p, size_t gp, size_t g) {
    Pair k = {0};
    Count f_num = {0};
    pair_floor_frac(&k, &f_num, p, gp);

    /* Exact power of two when f == 0. */
    if (!f_num.n) {
        pair_zero(lo_out), pair_zero(hi_out);
        if (k.back.n) {
            if (k.back.n > 1) refuse("chart_pow2_neg: exponent overflow");
            size_t shift;
            if (ckd_add(&shift, g, (size_t)k.back.limb[0])) refuse("chart_pow2_neg: shift overflow");
            count_of(&lo_out->fore, 1);
            count_shl(&lo_out->fore, &lo_out->fore, shift);
            count_copy(&hi_out->fore, &lo_out->fore);
        } else {
            size_t kv = k.fore.n ? (size_t)k.fore.limb[0] : (size_t)0;
            if (k.fore.n > 1 || kv > g) {
                /* 0 < 2^(-k) < 2^(-g) */
                count_of(&hi_out->fore, 1);
            } else {
                count_of(&lo_out->fore, 1);
                count_shl(&lo_out->fore, &lo_out->fore, g - kv);
                count_copy(&hi_out->fore, &lo_out->fore);
            }
        }
        pair_free(&k), count_free(&f_num);
        return;
    }

    /* Extreme positive k > g: 0 < 2^(-(k+f)) < 2^(-k) <= 2^(-g) — sound [0, 2^(-g)] with zero cliff! */
    if (k.fore.n && (k.fore.n > 1 || (size_t)k.fore.limb[0] > g)) {
        pair_zero(lo_out), pair_zero(hi_out);
        count_of(&hi_out->fore, 1);
        pair_free(&k), count_free(&f_num);
        return;
    }

    /* Determine working grain G so scaling by 2^(-k) still preserves grain g. */
    size_t G;
    if (k.back.n) {
        if (k.back.n > 1) refuse("chart_pow2_neg: negative exponent magnitude overflow");
        size_t mag = (size_t)k.back.limb[0], need;
        if (ckd_add(&need, g, mag)) refuse("chart_pow2_neg: working grain overflow");
        G = pad_bits(need);
    } else {
        G = pad_bits(g);
    }

    /* Enclose u = f * ln(2) in [u_lo, u_hi] at grain G (0 <= u_lo <= u_hi <= 2^G). */
    SignedDyadic l2 = {0};
    chart_ln2(&l2, grain_shift(G));
    Count num_lo = {0}, num_hi = {0}, u_lo = {0}, u_hi = {0}, oneG = {0};
    count_of(&oneG, 1);
    count_shl(&oneG, &oneG, G);
    count_multiply(&num_lo, &f_num, &l2.lo.fore);
    count_multiply(&num_hi, &f_num, &l2.hi.fore);
    count_shr_rem(&u_lo, NULL, &num_lo, gp);
    bool rem = false;
    count_shr_rem(&u_hi, &rem, &num_hi, gp);
    if (rem) count_add_small(&u_hi, 1);
    if (count_order(&u_hi, &oneG) == ABOVE) count_copy(&u_hi, &oneG); /* f < 1, ln 2 < 1 => f ln 2 < 1 */

    /* exp(-u) is decreasing: lower bound from -u_hi, upper bound from -u_lo. */
    Pair neg_uhi = {0}, neg_ulo = {0}, elo = {0}, ehi = {0}, dummy = {0};
    count_copy(&neg_uhi.back, &u_hi);
    count_copy(&neg_ulo.back, &u_lo);
    exp_point_unit(&elo, &dummy, &neg_uhi, G, G);
    exp_point_unit(&dummy, &ehi, &neg_ulo, G, G);
    pair_free(&dummy);

    /* Multiply [elo, ehi] (at grain G) by 2^(-k) and round outward to grain g. */
    if (k.back.n) {
        size_t mag = (size_t)k.back.limb[0];
        pair_shl(&elo, &elo, mag);
        pair_shl(&ehi, &ehi, mag);
        pair_scale_grain(lo_out, &elo, G, g, false);
        pair_scale_grain(hi_out, &ehi, G, g, true);
    } else {
        size_t mag = k.fore.n ? (size_t)k.fore.limb[0] : (size_t)0;
        size_t from_g;
        if (ckd_add(&from_g, G, mag)) refuse("chart_pow2_neg: shift overflow");
        pair_scale_grain(lo_out, &elo, from_g, g, false);
        pair_scale_grain(hi_out, &ehi, from_g, g, true);
    }

    signed_dyadic_free(&l2);
    count_free(&f_num), count_free(&num_lo), count_free(&num_hi);
    count_free(&u_lo), count_free(&u_hi), count_free(&oneG);
    pair_free(&k), pair_free(&neg_uhi), pair_free(&neg_ulo), pair_free(&elo), pair_free(&ehi);
}

void chart_pow2_neg(SignedDyadic *out, const SignedDyadic *x, GrainShift g) {
    Pair lo = {0}, hi = {0}, dummy = {0};
    if (pair_cmp(&x->lo, &x->hi) == SAME) {
        pow2_neg_point(&lo, &hi, &x->lo, x->g.v, g.v);
    } else {
        /* 2^(-x) is strictly decreasing: lo from x.hi, hi from x.lo. */
        pow2_neg_point(&lo, &dummy, &x->hi, x->g.v, g.v);
        pow2_neg_point(&dummy, &hi, &x->lo, x->g.v, g.v);
        pair_free(&dummy);
    }
    SignedDyadic res = {.lo = lo, .hi = hi, .g = g};
    signed_dyadic_free(out);
    *out = res;
}

static bool pair_u64(const Pair *p, size_t *v) {
    if (p->back.n || p->fore.n > 1) return false;
    *v = p->fore.n ? (size_t)p->fore.limb[0] : 0;
    return true;
}

/* Outward enclosure of log2(2^a + 2^b) = max(a, b) + log2(1 + 2^(-|a - b|)). */
void chart_log2_add(SignedDyadic *out, const SignedDyadic *a, const SignedDyadic *b, GrainShift g) {
    size_t alo64, ahi64, blo64, bhi64;
    DyadicEnc64 tail64;
    if (pair_u64(&a->lo, &alo64) && pair_u64(&a->hi, &ahi64) && pair_u64(&b->lo, &blo64) && pair_u64(&b->hi, &bhi64) &&
        chart64_log2_add_tail((DyadicEnc64){alo64, ahi64, a->g}, (DyadicEnc64){blo64, bhi64, b->g}, g, &tail64)) {
        SignedDyadic res = {.g = g};
        count_of(&res.lo.fore, tail64.lo), count_of(&res.hi.fore, tail64.hi);
        signed_dyadic_free(out), *out = res;
        return;
    }
    size_t G = pad_bits(g.v), gmax = a->g.v > b->g.v ? a->g.v : b->g.v;
    if (G > gmax) gmax = G;

    Pair alo = {0}, ahi = {0}, blo = {0}, bhi = {0};
    pair_shl(&alo, &a->lo, gmax - a->g.v);
    pair_shl(&ahi, &a->hi, gmax - a->g.v);
    pair_shl(&blo, &b->lo, gmax - b->g.v);
    pair_shl(&bhi, &b->hi, gmax - b->g.v);

    /* Enclosure of max(a, b) */
    Pair mlo = {0}, mhi = {0};
    pair_copy(&mlo, pair_cmp(&alo, &blo) == ABOVE ? &alo : &blo);
    pair_copy(&mhi, pair_cmp(&ahi, &bhi) == ABOVE ? &ahi : &bhi);

    /* Enclosure of d = |a - b|: d_lo = max(0, alo - bhi, blo - ahi), d_hi = max(ahi - blo, bhi - alo). */
    Pair d1 = {0}, d2 = {0}, d_lo = {0}, d_hi = {0}, z = {0};
    pair_zero(&z);
    pair_diff(&d1, &alo, &bhi);
    pair_diff(&d2, &blo, &ahi);
    if (pair_cmp(&d1, &z) == ABOVE) pair_copy(&d_lo, &d1);
    else if (pair_cmp(&d2, &z) == ABOVE) pair_copy(&d_lo, &d2);
    pair_diff(&d1, &ahi, &blo);
    pair_diff(&d2, &bhi, &alo);
    pair_copy(&d_hi, pair_cmp(&d1, &d2) == ABOVE ? &d1 : &d2);

    /* Certified tail shortcut: if d_lo >= g + 1, carry lies strictly in (0, 2^(-g)). */
    Pair thresh = {0};
    size_t need;
    if (ckd_add(&need, g.v, (size_t)1)) refuse("chart_log2_add: grain overflow");
    count_of(&thresh.fore, need);
    pair_shl(&thresh, &thresh, gmax);
    if (pair_cmp(&d_lo, &thresh) != BELOW) {
        Pair one_ulp = {0};
        count_of(&one_ulp.fore, 1);
        SignedDyadic res = {.lo = mlo, .hi = mhi, .g = grain_shift(gmax)};
        signed_dyadic_coarsen(&res, &res, g);
        pair_sum(&res.hi, &res.hi, &one_ulp);
        pair_free(&one_ulp), pair_free(&thresh);
        pair_free(&alo), pair_free(&ahi), pair_free(&blo), pair_free(&bhi);
        pair_free(&d1), pair_free(&d2), pair_free(&d_lo), pair_free(&d_hi), pair_free(&z);
        signed_dyadic_free(out);
        *out = res;
        return;
    }

    /* Full carry: 2^(-d) lies in [2^(-d_hi), 2^(-d_lo)], so 1 + 2^(-d) lies in [1, 2]. */
    SignedDyadic d_enc = {.lo = d_lo, .hi = d_hi, .g = grain_shift(gmax)};
    SignedDyadic w_enc = {0};
    chart_pow2_neg(&w_enc, &d_enc, grain_shift(G));

    Count scaleG = {0}, c_num_lo = {0}, c_num_hi = {0};
    count_of(&scaleG, 1);
    count_shl(&scaleG, &scaleG, G);
    count_add(&c_num_lo, &scaleG, &w_enc.lo.fore);
    count_add(&c_num_hi, &scaleG, &w_enc.hi.fore);
    Count twoG = {0};
    count_shl(&twoG, &scaleG, 1);
    if (count_order(&c_num_lo, &twoG) == ABOVE) count_copy(&c_num_lo, &twoG);
    if (count_order(&c_num_hi, &twoG) == ABOVE) count_copy(&c_num_hi, &twoG);

    SignedDyadic ln_lo = {0}, ln_hi = {0}, l2 = {0};
    chart_ln_unit(&ln_lo, &c_num_lo, &scaleG, grain_shift(G));
    chart_ln_unit(&ln_hi, &c_num_hi, &scaleG, grain_shift(G));
    chart_ln2(&l2, grain_shift(G));

    Count clo_num = {0}, chi_num = {0}, clo = {0}, chi = {0};
    count_shl(&clo_num, &ln_lo.lo.fore, G);
    count_shl(&chi_num, &ln_hi.hi.fore, G);
    count_div_floor_ceil(&clo, NULL, &clo_num, &l2.hi.fore);
    count_div_floor_ceil(NULL, &chi, &chi_num, &l2.lo.fore);

    SignedDyadic max_enc = {.lo = mlo, .hi = mhi, .g = grain_shift(gmax)};
    SignedDyadic carry = {0};
    count_copy(&carry.lo.fore, &clo);
    count_copy(&carry.hi.fore, &chi);
    carry.g = grain_shift(G);
    signed_dyadic_add(out, &max_enc, &carry, g);

    pair_free(&thresh), pair_free(&alo), pair_free(&ahi), pair_free(&blo), pair_free(&bhi);
    pair_free(&d1), pair_free(&d2), pair_free(&z);
    signed_dyadic_free(&d_enc), signed_dyadic_free(&w_enc), signed_dyadic_free(&max_enc);
    signed_dyadic_free(&ln_lo), signed_dyadic_free(&ln_hi), signed_dyadic_free(&l2), signed_dyadic_free(&carry);
    count_free(&scaleG), count_free(&twoG), count_free(&c_num_lo), count_free(&c_num_hi);
    count_free(&clo_num), count_free(&chi_num), count_free(&clo), count_free(&chi);
}

/* ---- Ziv adaptive cut refinement ---- */
EncOrder chart_ziv_order(ChartOracle oa, const void *ca, ChartOracle ob, const void *cb,
                         GrainShift start_g, GrainShift max_g, GrainShift *used_g) {
    size_t g = start_g.v ? start_g.v : (size_t)1;
    if (g > max_g.v) g = max_g.v;
    for (;;) {
        SignedDyadic a = {0}, b = {0};
        oa(&a, ca, grain_shift(g));
        ob(&b, cb, grain_shift(g));
        EncOrder ord = signed_dyadic_order(&a, &b);
        signed_dyadic_free(&a), signed_dyadic_free(&b);
        if (used_g) *used_g = grain_shift(g);
        if (ord != ENC_OVERLAP || g >= max_g.v) return ord;
        size_t next;
        g = (ckd_mul(&next, g, two_val()) || next > max_g.v) ? max_g.v : next;
    }
}

typedef struct { const Count *p, *q; } RatioCtx;
static void ratio_log2_oracle(SignedDyadic *out, const void *ctx, GrainShift g) {
    const RatioCtx *r = (const RatioCtx *)ctx;
    chart_log2_ratio(out, r->p, r->q, g);
}
static void const_dyadic_oracle(SignedDyadic *out, const void *ctx, GrainShift g) {
    (void)g;
    signed_dyadic_copy(out, (const SignedDyadic *)ctx);
}

EncOrder chart_ziv_log2_cmp(const Count *p1, const Count *q1, const Count *p2, const Count *q2,
                            GrainShift start_g, GrainShift max_g, GrainShift *used_g) {
    RatioCtx c1 = {.p = p1, .q = q1}, c2 = {.p = p2, .q = q2};
    return chart_ziv_order(ratio_log2_oracle, &c1, ratio_log2_oracle, &c2, start_g, max_g, used_g);
}

EncOrder chart_ziv_log2_cut(const Count *p, const Count *q, const SignedDyadic *cut,
                            GrainShift start_g, GrainShift max_g, GrainShift *used_g) {
    RatioCtx c1 = {.p = p, .q = q};
    return chart_ziv_order(ratio_log2_oracle, &c1, const_dyadic_oracle, cut, start_g, max_g, used_g);
}
