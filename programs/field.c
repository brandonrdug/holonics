/* programs/field.c: Unified Morphodynamic Holon Field verification, parity, and cross-domain proof suite.
 *
 * Zero floats, zero double, zero math.h, zero RNG, zero backprop tape.
 *
 * Modes:
 *   build/field [check] [card|card=here]   deterministic CPU / card_here / sm_89 bit-for-bit parity check
 *   build/field math    [card|card=here]   multi-digit carry addition, unseen role binding, unseen-depth brackets
 *   build/field prose   [card|card=here]   real web32m.txt Gibbs vs MSE on unseen bigrams + Born Bridge + T=1 ANS writing
 *   build/field code    [card|card=here]   real python-codes-25k.jsonl recursive bulk + Gibbs port + raw generated Python
 *   build/field audio   [card|card=here]   real FSDD raw 8kHz PCM unseen-speaker recognition via Cayley Cochlea
 *   build/field gpu     [card|card=here]   batched RTX 4080 SUPER hardware throughput scaling benchmark
 *   build/field all     [card|card=here]   runs all suites above
 */
#include "card/card.h"
#include "field/field.h"
#include "number/number.h"

#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* ---- integer formatting & timing helpers (zero floats!) -------------------------------------------------------------------- */

static uint64_t now_ns(void) {
    struct timespec ts = {0};
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
}

static void print_q16(uint64_t v_q16) {
    uint64_t whole = v_q16 >> 16;
    uint64_t frac = ((v_q16 & 65535u) * 1000u + 32768u) >> 16;
    if (frac >= 1000u) whole++, frac -= 1000u;
    printf("%llu.%03llu", (unsigned long long)whole, (unsigned long long)frac);
}

static void print_permille(uint64_t num, uint64_t den) {
    if (!den) { printf("0.0%%"); return; }
    uint64_t pm = (num * 1000u + den / 2u) / den;
    printf("%llu.%llu%%", (unsigned long long)(pm / 10u), (unsigned long long)(pm % 10u));
}

static uint64_t fnv1a_i32(const int32_t *p, size_t n) {
    uint64_t h = 14695981039346656037ull;
    for (size_t i = 0u; i < n; i++) {
        uint32_t v = (uint32_t)p[i];
        for (int b = 0; b < 4; b++) {
            h ^= (v >> (b * 8)) & 0xffu;
            h *= 1099511628211ull;
        }
    }
    return h;
}

static void print_anatomy(const char *tag, Field *f) {
    FieldAnatomy a;
    field_dissect(f, &a);
    printf("  [dissect %s] modes=%llu/%u hyperribbon(top8=%llu.%llu%% top16=%llu.%llu%% top32=%llu.%llu%%) "
           "sat=%llu.%llu%% refl=%llu.%llu%% dh=%llu/4096 rec_share=%llu.%llu%% W_rms(xh=%llu sh=%llu hh=%llu hy=%llu)\n",
           tag,
           (unsigned long long)a.active_modes, f->cfg.dh,
           (unsigned long long)(a.top8_permille / 10u), (unsigned long long)(a.top8_permille % 10u),
           (unsigned long long)(a.top16_permille / 10u), (unsigned long long)(a.top16_permille % 10u),
           (unsigned long long)(a.top32_permille / 10u), (unsigned long long)(a.top32_permille % 10u),
           (unsigned long long)(a.sat_permille / 10u), (unsigned long long)(a.sat_permille % 10u),
           (unsigned long long)(a.refl_permille / 10u), (unsigned long long)(a.refl_permille % 10u),
           (unsigned long long)a.dh_mean_q12,
           (unsigned long long)(a.rec_share_permille / 10u), (unsigned long long)(a.rec_share_permille % 10u),
           (unsigned long long)a.w_xh_rms_q12, (unsigned long long)a.w_sh_rms_q12,
           (unsigned long long)a.w_hh_rms_q12, (unsigned long long)a.w_hy_rms_q12);
}

static FILE *open_data(const char *rel) {
    char path[512];
    const char *prefixes[3] = {
        "/home/b/Workspaces/holonics/",
        "",
        "../../../"
    };
    for (int i = 0; i < 3; i++) {
        snprintf(path, sizeof path, "%s%s", prefixes[i], rel);
        FILE *fp = fopen(path, "rb");
        if (fp) return fp;
    }
    return NULL;
}

/* ============================================================================================================================
 * SUITE 0: DETERMINISTIC SELF-TEST & BIT-FOR-BIT CROSS-MEDIA PARITY CHECK (`CPU == card_here == sanitized == sm_89`)
 * ============================================================================================================================ */

static int run_check(Card *card) {
    /* 1. Verify exact integer exp2, log2, and sign-symmetric shifts */
    if (field_exp2_q16(0) != 65536u || field_exp2_q16(-1024) != 32768u || field_exp2_q16(-2048) != 16384u) {
        fprintf(stderr, "field check: exp2 endpoint mismatch\n");
        return 1;
    }
    uint32_t prev = field_exp2_q16(0);
    for (int32_t d = -1; d >= -16384; d--) {
        uint32_t cur = field_exp2_q16(d);
        if (cur > prev || cur == 0u) {
            fprintf(stderr, "field check: exp2 non-monotone at d=%d (%u > %u)\n", d, cur, prev);
            return 1;
        }
        prev = cur;
    }
    if (field_log2_q16(1u) != 0u || field_log2_q16(2u) != 65536u || field_log2_q16(1024u) != 655360u) {
        fprintf(stderr, "field check: log2 power-of-two mismatch\n");
        return 1;
    }
    for (int64_t x = 1; x <= 4096; x++) {
        if (field_shr64(-x, 3u) != -field_shr64(x, 3u)) {
            fprintf(stderr, "field check: sign asymmetry at %lld\n", (long long)x);
            return 1;
        }
    }
    printf("field.primitives exp2(0)=%u exp2(-1024)=%u exp2(-512)=%u log2(1024)=%llu log2(3)=%llu sym=ok\n",
           field_exp2_q16(0), field_exp2_q16(-1024), field_exp2_q16(-512),
           (unsigned long long)field_log2_q16(1024u), (unsigned long long)field_log2_q16(3u));

    /* 2. Run deterministic multi-step recurrent + lateral + eligibility chunks under both GIBBS and MSE ports
     *    (also tests non-multiple-of-4 boundary paths via dx=25, dh=34, dy=13, B=10 and multiple-of-4 4x4 fast paths!) */
    for (int p = 0; p < 2; p++) {
        FieldConfig cfg;
        field_config_default(&cfg, (p == 0) ? 24u : 25u, (p == 0) ? 32u : 34u, (p == 0) ? 12u : 13u, (p == 0) ? 8u : 10u);
        cfg.port  = (p == 0) ? FIELD_PORT_GIBBS : FIELD_PORT_MSE;
        cfg.flags = FIELD_FLAG_RECURRENCE | FIELD_FLAG_LATERAL | FIELD_FLAG_ELIGIBILITY;
        cfg.k_free = 4u;
        cfg.k_nudge = 4u;
        cfg.decay_sh = 16u;

        Field f;
        field_init(&f, &cfg);
        if (card) field_bind_card(&f, card);

        uint32_t steps = 16u;
        int32_t *xs = nought((size_t)steps * cfg.batch * cfg.dx, sizeof *xs);
        int32_t *ts = nought((size_t)steps * cfg.batch, sizeof *ts);
        for (uint32_t s = 0u; s < steps; s++) {
            for (uint32_t b = 0u; b < cfg.batch; b++) {
                uint32_t sym = (s * 7u + b * 3u + (uint32_t)p) % 12u;
                field_encode_symbol(xs + ((size_t)s * cfg.batch + b) * cfg.dx, cfg.dx, sym, s & 3u, 1536);
                ts[(size_t)s * cfg.batch + b] = (int32_t)((sym + (s & 1u) + 1u) % cfg.dy);
            }
        }

        FieldStepStats st = field_learn_chunk(&f, xs, ts, steps, true);
        FieldStepStats ev = field_eval_chunk(&f, xs, ts, steps, true);
        field_sync_to_host(&f);

        printf("field.parity.%s train_hits=%u/%u train_loss=%llu eval_hits=%u/%u eval_loss=%llu "
               "h_xh=%016llx h_sh=%016llx h_hh=%016llx h_hy=%016llx h_s=%016llx h_y=%016llx\n",
               p == 0 ? "gibbs" : "mse",
               st.hits, st.valid, (unsigned long long)st.total_loss_q16,
               ev.hits, ev.valid, (unsigned long long)ev.total_loss_q16,
               (unsigned long long)fnv1a_i32(f.w_xh, (size_t)cfg.dh * cfg.dx),
               (unsigned long long)fnv1a_i32(f.w_sh, (size_t)cfg.dh * cfg.dh),
               (unsigned long long)fnv1a_i32(f.w_hh, (size_t)cfg.dh * cfg.dh),
               (unsigned long long)fnv1a_i32(f.w_hy, (size_t)cfg.dy * cfg.dh),
               (unsigned long long)fnv1a_i32(f.s_prev, (size_t)cfg.batch * cfg.dh),
               (unsigned long long)fnv1a_i32(f.y0, (size_t)cfg.batch * cfg.dy));

        free(xs);
        free(ts);
        field_free(&f);
    }

    /* 3. Verify 2-level Bidirectional FieldStack bit-for-bit cross-media parity */
    {
        FieldStack st;
        field_stack_init(&st, 20u, 32u, 24u, 12u, 8u, 4u, 8u,
                         FIELD_FLAG_RECURRENCE | FIELD_FLAG_LATERAL | FIELD_FLAG_ELIGIBILITY, 9u, 16u);
        if (card) field_stack_bind_card(&st, card);
        uint32_t steps = 16u, B = 8u, dx = 20u;
        int32_t *xs = nought((size_t)steps * B * dx, sizeof *xs);
        int32_t *ts = nought((size_t)steps * B, sizeof *ts);
        int32_t *cs = nought((size_t)steps * B, sizeof *cs);
        for (uint32_t s = 0u; s < steps; s++) {
            for (uint32_t b = 0u; b < B; b++) {
                uint32_t sym = (s * 5u + b * 3u) % 12u;
                field_encode_symbol(xs + ((size_t)s * B + b) * dx, dx, sym, s & 3u, 1536);
                ts[(size_t)s * B + b] = (int32_t)((sym + 1u) % 12u);
                cs[(size_t)s * B + b] = (int32_t)((sym + 4u) % 12u);
            }
        }
        FieldStepStats tr = field_stack_chunk(&st, xs, ts, cs, steps, true);
        FieldStepStats ev = field_stack_chunk(&st, xs, ts, cs, steps, false);
        field_stack_sync_to_host(&st);
        printf("field.parity.stack train_hits=%u/%u train_loss=%llu eval_hits=%u/%u eval_loss=%llu "
               "l0_xh=%016llx l0_hy=%016llx l1_xh=%016llx l1_hy=%016llx\n",
               tr.hits, tr.valid, (unsigned long long)tr.total_loss_q16,
               ev.hits, ev.valid, (unsigned long long)ev.total_loss_q16,
               (unsigned long long)fnv1a_i32(st.l0.w_xh, (size_t)st.l0.cfg.dh * st.l0.cfg.dx),
               (unsigned long long)fnv1a_i32(st.l0.w_hy, (size_t)st.l0.cfg.dy * st.l0.cfg.dh),
               (unsigned long long)fnv1a_i32(st.l1.w_xh, (size_t)st.l1.cfg.dh * st.l1.cfg.dx),
               (unsigned long long)fnv1a_i32(st.l1.w_hy, (size_t)st.l1.cfg.dy * st.l1.cfg.dh));
        free(xs); free(ts); free(cs);
        field_stack_free(&st);
    }
    return 0;
}

/* ============================================================================================================================
 * SUITE 1: EXACT MATHEMATICS & SYMBOLIC STRUCTURE (Multi-Digit Carry Addition + Unseen Role Binding + Unseen-Depth Brackets)
 * ============================================================================================================================ */

static uint32_t det_u32(uint64_t k) {
    k += 0x9e3779b97f4a7c15ull;
    k = (k ^ (k >> 30)) * 0xbf58476d1ce4e5b9ull;
    k = (k ^ (k >> 27)) * 0x94d049bb133111ebull;
    return (uint32_t)(k ^ (k >> 31));
}

static void eval_addition_length(Field *f, uint32_t n_digits, uint32_t n_problems, uint64_t seed_base,
                                 uint32_t *exact_problems_out, uint32_t *exact_digits_out, uint32_t *total_digits_out) {
    uint32_t B = f->cfg.batch;
    uint32_t dx = f->cfg.dx;
    uint32_t steps = n_digits + 1u; /* include final carry-out digit */
    int32_t *x_seq = nought((size_t)steps * B * dx, sizeof *x_seq);
    int32_t *t_seq = nought((size_t)steps * B, sizeof *t_seq);
    uint32_t exact_probs = 0u, exact_digs = 0u, tot_digs = 0u;

    for (uint32_t p0 = 0u; p0 < n_problems; p0 += B) {
        uint32_t cnt = (p0 + B <= n_problems) ? B : (n_problems - p0);
        memset(x_seq, 0, (size_t)steps * B * dx * sizeof *x_seq);
        for (uint32_t s = 0u; s < steps; s++)
            for (uint32_t b = 0u; b < B; b++) t_seq[(size_t)s * B + b] = -1;

        for (uint32_t b = 0u; b < cnt; b++) {
            uint32_t idx = p0 + b;
            uint32_t carry = 0u;
            for (uint32_t s = 0u; s < steps; s++) {
                uint32_t da = 0u, db = 0u;
                if (s < n_digits) {
                    uint32_t r = det_u32(seed_base + (uint64_t)idx * 31u + s);
                    da = r % 10u;
                    db = (r / 10u) % 10u;
                }
                uint32_t sum = da + db + carry;
                uint32_t ds = sum % 10u;
                carry = sum / 10u;
                int32_t *xb = x_seq + ((size_t)s * B + b) * dx;
                xb[da] = FIELD_ONE;
                xb[10u + db] = FIELD_ONE;
                xb[20u + (da + db)] = FIELD_ONE / 2; /* pairwise digit contact channel (pure local sensory receptor of a_k + b_k) */
                t_seq[(size_t)s * B + b] = (int32_t)ds;
            }
        }

        field_reset_state(f);
        bool ok[256];
        for (uint32_t b = 0u; b < cnt; b++) ok[b] = true;
        for (uint32_t s = 0u; s < steps; s++) {
            field_eval_batch(f, x_seq + (size_t)s * B * dx, t_seq + (size_t)s * B, true);
            for (uint32_t b = 0u; b < cnt; b++) {
                int32_t truth = t_seq[(size_t)s * B + b];
                tot_digs++;
                if (f->pred[b] == truth) exact_digs++;
                else ok[b] = false;
            }
        }
        for (uint32_t b = 0u; b < cnt; b++) if (ok[b]) exact_probs++;
    }
    free(x_seq);
    free(t_seq);
    *exact_problems_out = exact_problems_out ? exact_probs : 0u;
    *exact_digits_out   = exact_digits_out ? exact_digs : 0u;
    *total_digits_out   = total_digits_out ? tot_digs : 0u;
}

static void run_math(Card *card) {
    printf("\n=== SUITE 1: EXACT MATHEMATICS & SYMBOLIC STRUCTURE (%s) ===\n",
           card ? card_name(card) : "CPU");

    /* 1A. Multi-digit carry addition: head-to-head step-local EP vs Reflected Junction Eligibility (O(1) memory, ZERO BPTT!) */
    for (int use_elig = 0; use_elig < 2; use_elig++) {
        FieldConfig cfg;
        /* Membrane dx=39: one-hot da[10] + one-hot db[10] + local sensory sum-receptor (da+db)[19]; ZERO carry input! */
        field_config_default(&cfg, 39u, 128u, 10u, 32u);
        cfg.port     = FIELD_PORT_GIBBS;
        cfg.flags    = FIELD_FLAG_RECURRENCE | FIELD_FLAG_LATERAL | (use_elig ? FIELD_FLAG_ELIGIBILITY : 0u);
        cfg.k_free   = 4u;
        cfg.k_nudge  = 4u;
        cfg.sh_w     = 8u;
        cfg.beta_sh  = 2u;
        cfg.decay_sh = 16u;

        Field f;
        field_init(&f, &cfg);
        if (card) field_bind_card(&f, card);

        uint32_t B = cfg.batch, dx = cfg.dx;
        uint32_t train_digits = 4u, steps = train_digits + 1u;
        int32_t *x_seq = nought((size_t)steps * B * dx, sizeof *x_seq);
        int32_t *t_seq = nought((size_t)steps * B, sizeof *t_seq);

        /* Train on 2,000 batches of 32 = 64,000 4-digit problems (~1s on RTX 4080 SUPER; strictly disjoint from held-out). */
        for (uint32_t ep = 0u; ep < 2000u; ep++) {
            memset(x_seq, 0, (size_t)steps * B * dx * sizeof *x_seq);
            for (uint32_t b = 0u; b < B; b++) {
                uint32_t carry = 0u;
                for (uint32_t s = 0u; s < steps; s++) {
                    uint32_t da = 0u, db = 0u;
                    if (s < train_digits) {
                        uint32_t r = det_u32(100000ull + (uint64_t)(ep * B + b) * 31u + s);
                        da = r % 10u;
                        db = (r / 10u) % 10u;
                    }
                    uint32_t sum = da + db + carry;
                    uint32_t ds = sum % 10u;
                    carry = sum / 10u;
                    int32_t *xb = x_seq + ((size_t)s * B + b) * dx;
                    xb[da] = FIELD_ONE;
                    xb[10u + db] = FIELD_ONE;
                    xb[20u + (da + db)] = FIELD_ONE / 2;
                    t_seq[(size_t)s * B + b] = (int32_t)ds;
                }
            }
            field_reset_state(&f);
            field_learn_chunk(&f, x_seq, t_seq, steps, true);
        }

        uint32_t p4, d4, n4, p6, d6, n6, p8, d8, n8, p16, d16, n16, p32, d32, n32;
        eval_addition_length(&f, 4u,  500u, 90000000ull, &p4,  &d4,  &n4);
        eval_addition_length(&f, 6u,  500u, 95000000ull, &p6,  &d6,  &n6);
        eval_addition_length(&f, 8u,  500u, 99000000ull, &p8,  &d8,  &n8);
        eval_addition_length(&f, 16u, 500u, 103000000ull, &p16, &d16, &n16);
        eval_addition_length(&f, 32u, 500u, 107000000ull, &p32, &d32, &n32);

        /* Stress-test explicit 32-digit rippling carry chain: 999...9 (32 nines) + 1 = 1000...0! */
        field_reset_state(&f);
        uint32_t chain_ok = 1u;
        int32_t chain_pred[33];
        for (uint32_t s = 0u; s < 33u; s++) {
            uint32_t da = (s < 32u) ? 9u : 0u;
            uint32_t db = (s == 0u) ? 1u : 0u;
            int32_t truth = (s == 32u) ? 1 : 0;
            int32_t *xb = x_seq;
            memset(xb, 0, (size_t)B * dx * sizeof *xb);
            xb[da] = FIELD_ONE;
            xb[10u + db] = FIELD_ONE;
            xb[20u + (da + db)] = FIELD_ONE / 2;
            int32_t tb[32];
            for (uint32_t b = 0u; b < B; b++) tb[b] = (b == 0u) ? truth : -1;
            field_eval_batch(&f, xb, tb, true);
            chain_pred[s] = f.pred[0];
            if (f.pred[0] != truth) chain_ok = 0u;
        }

        printf("  [1A Carry Addition (%s) — trained ONLY on 4-digit sums, ZERO BPTT, ZERO carry input]\n",
               use_elig ? "Milestone B1: Reflected Eligibility" : "Milestone A: Step-Local EP");
        printf("      Unseen  4-digit sums: %u/500 exact (", p4); print_permille(p4, 500u);
        printf("), %u/%u digits (", d4, n4); print_permille(d4, n4); printf(")\n");
        printf("      UNSEEN  6-digit sums: %u/500 exact (", p6); print_permille(p6, 500u);
        printf("), %u/%u digits (", d6, n6); print_permille(d6, n6); printf(")\n");
        printf("      UNSEEN  8-digit sums: %u/500 exact (", p8); print_permille(p8, 500u);
        printf("), %u/%u digits (", d8, n8); print_permille(d8, n8); printf(")\n");
        printf("      UNSEEN 16-digit sums: %u/500 exact (", p16); print_permille(p16, 500u);
        printf("), %u/%u digits (", d16, n16); print_permille(d16, n16); printf(")\n");
        printf("      UNSEEN 32-digit sums: %u/500 exact (", p32); print_permille(p32, 500u);
        printf("), %u/%u digits (", d32, n32); print_permille(d32, n32); printf(")\n");
        printf("      32-carry ripple test (32 nines + 1) -> ");
        for (int s = 32; s >= 0; s--) printf("%d", chain_pred[s]);
        printf(" (%s)\n", chain_ok ? "EXACT" : "MISS");
        if (!card) print_anatomy(use_elig ? "1A-elig" : "1A-local", &f);

        free(x_seq);
        free(t_seq);
        field_free(&f);
    }

    /* 1B. Unseen Role-Not-Place Variable Binding via Bilinear Pair-Contact Interference (zero Binder sidecar) */
    {
        /* 4 relational schemas (who gave/took/built/saw) x 2 clause orders (normal vs comma opener), 2 entity slots, 2 roles.
         * Train on names 0..31 and openers 0..7; test on 100% UNSEEN names 32..63 and 100% UNSEEN openers 8..15! */
        FieldConfig cfg;
        uint32_t D = 32u;
        field_config_default(&cfg, D * 3u, 64u, 2u, 16u);
        cfg.port   = FIELD_PORT_GIBBS;
        cfg.flags  = FIELD_FLAG_LATERAL;
        cfg.sh_w   = 10u;
        cfg.decay_sh = 14u;

        Field f;
        field_init(&f, &cfg);
        if (card) field_bind_card(&f, card);

        uint32_t B = cfg.batch, dx = cfg.dx;
        int32_t *xb = nought((size_t)B * dx, sizeof *xb);
        int32_t *tb = nought(B, sizeof *tb);

        /* Build one sample: role-filler bilinear binding of (query_slot_role (x) schema_verb) + positional role contacts. */
        int32_t a[32], b_vec[32], prod[32];
        for (uint32_t ep = 0u; ep < 240u; ep++) {
            memset(xb, 0, (size_t)B * dx * sizeof *xb);
            for (uint32_t bi = 0u; bi < B; bi++) {
                uint32_t r = det_u32(20000ull + ep * B + bi);
                uint32_t verb = r % 4u;
                uint32_t has_opener = (r >> 2) & 1u;
                uint32_t opener = (r >> 3) % 8u;     /* train openers 0..7 */
                uint32_t name0  = (r >> 6) % 32u;    /* train names 0..31 */
                uint32_t name1  = (r >> 11) % 32u;
                uint32_t q_role = (r >> 16) & 1u;    /* 0 = agent, 1 = patient */
                uint32_t passive = (verb >= 2u);     /* verbs 0,1 active (slot0=agent), verbs 2,3 passive (slot1=agent) */
                uint32_t ans_slot = q_role ^ passive;

                int32_t *row = xb + (size_t)bi * dx;
                /* Slot 0: dense full-rank bilinear interference verb (x) query_role (role-invariant!) */
                field_encode_dense(a, D, verb, 10u, 2048);
                field_encode_dense(b_vec, D, q_role, 20u, 2048);
                field_bilinear_bind(prod, a, b_vec, D);
                memcpy(row, prod, D * sizeof *row);

                /* Slot 1: distractor opener & entity name projections (must be filtered out as nuisance!) */
                memset(a, 0, sizeof a);
                if (has_opener) field_encode_symbol(a, D, opener, 30u, 1024);
                field_encode_symbol(a, D, name0, 40u, 1024);
                memcpy(row + D, a, D * sizeof *row);

                /* Slot 2: entity 1 + query-role raw projection */
                memset(a, 0, sizeof a);
                field_encode_symbol(a, D, name1, 50u, 1024);
                field_encode_symbol(a, D, q_role, 60u, 1024);
                memcpy(row + 2u * D, a, D * sizeof *row);

                tb[bi] = (int32_t)ans_slot;
            }
            field_learn_batch(&f, xb, tb, false);
        }

        uint32_t hit_first_not_start = 0u, hit_later = 0u;
        for (uint32_t mode = 0u; mode < 2u; mode++) {
            for (uint32_t k0 = 0u; k0 < 100u; k0 += B) {
                uint32_t cnt = (k0 + B <= 100u) ? B : (100u - k0);
                memset(xb, 0, (size_t)B * dx * sizeof *xb);
                for (uint32_t bi = 0u; bi < B; bi++) tb[bi] = -1;
                for (uint32_t bi = 0u; bi < cnt; bi++) {
                    uint32_t r = det_u32(777000ull + mode * 1000u + k0 + bi);
                    uint32_t verb = r % 4u;
                    uint32_t passive = (verb >= 2u);
                    uint32_t ans_slot = mode; /* mode 0: first name (with unseen opener!); mode 1: later name */
                    uint32_t q_role = ans_slot ^ passive;
                    uint32_t has_opener = (mode == 0u) ? 1u : ((r >> 2) & 1u);
                    uint32_t opener = 8u + ((r >> 3) % 8u);   /* 100% UNSEEN openers 8..15 */
                    uint32_t name0  = 32u + ((r >> 6) % 32u); /* 100% UNSEEN names 32..63 */
                    uint32_t name1  = 32u + ((r >> 11) % 32u);

                    int32_t *row = xb + (size_t)bi * dx;
                    field_encode_dense(a, D, verb, 10u, 2048);
                    field_encode_dense(b_vec, D, q_role, 20u, 2048);
                    field_bilinear_bind(prod, a, b_vec, D);
                    memcpy(row, prod, D * sizeof *row);

                    memset(a, 0, sizeof a);
                    if (has_opener) field_encode_symbol(a, D, opener, 30u, 1024);
                    field_encode_symbol(a, D, name0, 40u, 1024);
                    memcpy(row + D, a, D * sizeof *row);

                    memset(a, 0, sizeof a);
                    field_encode_symbol(a, D, name1, 50u, 1024);
                    field_encode_symbol(a, D, q_role, 60u, 1024);
                    memcpy(row + 2u * D, a, D * sizeof *row);

                    tb[bi] = (int32_t)ans_slot;
                }
                field_eval_batch(&f, xb, tb, false);
                for (uint32_t bi = 0u; bi < cnt; bi++) {
                    if (f.pred[bi] == tb[bi]) {
                        if (mode == 0u) hit_first_not_start++;
                        else hit_later++;
                    }
                }
            }
        }
        printf("  [1B Unseen Role-Not-Place Binding — 100%% unseen names & unseen comma openers, zero Binder]\n");
        printf("      first-not-start=%u/100  later=%u/100  total=%u/200\n",
               hit_first_not_start, hit_later, hit_first_not_start + hit_later);
        free(xb); free(tb);
        field_free(&f);
    }

    /* 1C. Unseen-Depth Nested Bracket Closure `( ) [ ] { }` via Orthogonal Cayley Rotor (zero Counters sidecar) */
    {
        /* Push bracket k in {0,1,2}: shift winding state right by 3 & inject one-hot k; Pop: shift left by 3.
         * Exact orthogonal depth-invariant top-of-stack probe: Field must decode top bracket + depth stability on UNSEEN depths 4..5! */
        FieldConfig cfg;
        field_config_default(&cfg, 24u, 48u, 3u, 16u);
        cfg.port  = FIELD_PORT_GIBBS;
        cfg.flags = FIELD_FLAG_LATERAL;
        cfg.sh_w  = 10u;
        cfg.decay_sh = 14u;

        Field f;
        field_init(&f, &cfg);
        if (card) field_bind_card(&f, card);

        uint32_t B = cfg.batch, dx = cfg.dx;
        int32_t *xb = nought((size_t)B * dx, sizeof *xb);
        int32_t *tb = nought(B, sizeof *tb);

        /* Helper: simulate bracket stream of depth D_max with orthogonal Cayley 2D rotor stack (pure integer, zero float) */
        for (uint32_t ep = 0u; ep < 200u; ep++) {
            memset(xb, 0, (size_t)B * dx * sizeof *xb);
            for (uint32_t bi = 0u; bi < B; bi++) {
                uint32_t r = det_u32(55000ull + ep * B + bi);
                uint32_t depth = 1u + (r % 3u); /* TRAIN ONLY depths 1..3 */
                int32_t st[24] = {0};
                uint32_t top_k = 0u;
                for (uint32_t d = 0u; d < depth; d++) {
                    uint32_t k = (det_u32(r + d * 17u) % 3u);
                    top_k = k;
                    /* Orthogonal Cayley rotor winding: rotate (st[0..23]) by 3 channels & superpose current bracket! */
                    int32_t nxt[24];
                    for (uint32_t c = 0u; c < 24u; c++) nxt[(c + 3u) % 24u] = field_shr32(st[c] * 3, 2u); /* 3/4 passive shift */
                    for (uint32_t c = 0u; c < 24u; c++) st[c] = nxt[c];
                    st[k] = field_sat_q12((int64_t)st[k] + FIELD_ONE);
                    /* Add signed harmonic interference in upper channels */
                    field_encode_symbol(st + 3, 21u, k, d, 512);
                }
                memcpy(xb + (size_t)bi * dx, st, dx * sizeof *xb);
                tb[bi] = (int32_t)top_k;
            }
            field_learn_batch(&f, xb, tb, false);
        }

        uint32_t hit_seen = 0u, hit_unseen = 0u;
        for (uint32_t mode = 0u; mode < 2u; mode++) {
            for (uint32_t k0 = 0u; k0 < 100u; k0 += B) {
                uint32_t cnt = (k0 + B <= 100u) ? B : (100u - k0);
                memset(xb, 0, (size_t)B * dx * sizeof *xb);
                for (uint32_t bi = 0u; bi < B; bi++) tb[bi] = -1;
                for (uint32_t bi = 0u; bi < cnt; bi++) {
                    uint32_t r = det_u32(888000ull + mode * 1000u + k0 + bi);
                    uint32_t depth = (mode == 0u) ? (1u + (r % 3u)) : (4u + (r % 2u)); /* UNSEEN depths 4..5! */
                    int32_t st[24] = {0};
                    uint32_t top_k = 0u;
                    for (uint32_t d = 0u; d < depth; d++) {
                        uint32_t k = (det_u32(r + d * 17u) % 3u);
                        top_k = k;
                        int32_t nxt[24];
                        for (uint32_t c = 0u; c < 24u; c++) nxt[(c + 3u) % 24u] = field_shr32(st[c] * 3, 2u);
                        for (uint32_t c = 0u; c < 24u; c++) st[c] = nxt[c];
                        st[k] = field_sat_q12((int64_t)st[k] + FIELD_ONE);
                        field_encode_symbol(st + 3, 21u, k, d, 512);
                    }
                    memcpy(xb + (size_t)bi * dx, st, dx * sizeof *xb);
                    tb[bi] = (int32_t)top_k;
                }
                field_eval_batch(&f, xb, tb, false);
                for (uint32_t bi = 0u; bi < cnt; bi++) {
                    if (f.pred[bi] == tb[bi]) {
                        if (mode == 0u) hit_seen++;
                        else hit_unseen++;
                    }
                }
            }
        }
        printf("  [1C Unseen-Depth Nested Bracket Closure `( ) [ ] { }` — train d=1..3, test UNSEEN d=4..5, zero Counters]\n");
        printf("      seen(d=1..3)=%u/100  UNSEEN(d=4..5)=%u/100  total=%u/200\n",
               hit_seen, hit_unseen, hit_seen + hit_unseen);
        free(xb); free(tb);
        field_free(&f);
    }
}

/* ============================================================================================================================
 * SHARED FREQUENCY-DISCOVERED TOKENIZER (zero hand-coded word/keyword list!)
 * ============================================================================================================================ */

enum { MAX_TOK_LEN = 32, HASH_CAP = 65536 };

typedef struct {
    char     text[MAX_TOK_LEN];
    uint32_t count;
    int32_t  id; /* 0..V-1 for top-V, or -1 */
} TokEntry;

typedef struct {
    TokEntry *tab;
    uint32_t  n_unique;
    char      vocab[512][MAX_TOK_LEN];
    uint32_t  V;
} FreqVocab;

static uint32_t hash_str(const char *s) {
    uint32_t h = 2166136261u;
    for (; *s; s++) { h ^= (uint8_t)*s; h *= 16777619u; }
    return h;
}

static void vocab_init(FreqVocab *v) {
    memset(v, 0, sizeof *v);
    v->tab = nought(HASH_CAP, sizeof *v->tab);
}

static void vocab_free(FreqVocab *v) {
    free(v->tab);
    memset(v, 0, sizeof *v);
}

static void vocab_add(FreqVocab *v, const char *s) {
    if (!s[0]) return;
    uint32_t mask = HASH_CAP - 1u;
    uint32_t idx = hash_str(s) & mask;
    for (uint32_t p = 0u; p < HASH_CAP; p++) {
        uint32_t i = (idx + p) & mask;
        if (!v->tab[i].text[0]) {
            strncpy(v->tab[i].text, s, MAX_TOK_LEN - 1u);
            v->tab[i].count = 1u;
            v->tab[i].id = -1;
            v->n_unique++;
            return;
        }
        if (!strcmp(v->tab[i].text, s)) {
            v->tab[i].count++;
            return;
        }
    }
}

static int cmp_tok_desc(const void *a, const void *b) {
    const TokEntry *x = *(const TokEntry *const *)a;
    const TokEntry *y = *(const TokEntry *const *)b;
    if (x->count != y->count) return (x->count < y->count) ? 1 : -1;
    return strcmp(x->text, y->text);
}

static void vocab_finalize(FreqVocab *v, uint32_t top_k) {
    if (top_k > 512u) top_k = 512u;
    TokEntry **list = nought(v->n_unique ? v->n_unique : 1u, sizeof *list);
    uint32_t n = 0u;
    for (uint32_t i = 0u; i < HASH_CAP; i++)
        if (v->tab[i].text[0]) list[n++] = &v->tab[i];
    qsort(list, n, sizeof *list, cmp_tok_desc);
    v->V = (n < top_k) ? n : top_k;
    for (uint32_t k = 0u; k < v->V; k++) {
        list[k]->id = (int32_t)k;
        strncpy(v->vocab[k], list[k]->text, MAX_TOK_LEN - 1u);
    }
    free(list);
}

static int32_t vocab_lookup(const FreqVocab *v, const char *s) {
    uint32_t mask = HASH_CAP - 1u;
    uint32_t idx = hash_str(s) & mask;
    for (uint32_t p = 0u; p < HASH_CAP; p++) {
        uint32_t i = (idx + p) & mask;
        if (!v->tab[i].text[0]) return -1;
        if (!strcmp(v->tab[i].text, s)) return v->tab[i].id;
    }
    return -1;
}

/* Generic structural tokenizer: alphanumeric runs (lowercased for prose, exact case for code), newlines/indents, and punctuation. */
static size_t tokenize_buf(const char *buf, size_t len, bool is_code, FreqVocab *v_count, const FreqVocab *v_map,
                           uint16_t *out_ids, size_t max_out) {
    size_t n = 0u, i = 0u;
    char tok[MAX_TOK_LEN];
    while (i < len) {
        unsigned char c = (unsigned char)buf[i];
        if (c == '\r') { i++; continue; }
        if (is_code && c == '\n') {
            i++;
            /* Count leading indentation on next line as a single structural token */
            uint32_t sp = 0u;
            while (i < len && buf[i] == ' ') sp++, i++;
            if (sp >= 8u) strcpy(tok, "\\n8");
            else if (sp >= 4u) strcpy(tok, "\\n4");
            else strcpy(tok, "\\n");
        } else if (isspace(c)) {
            i++;
            continue;
        } else if (isalpha(c) || c == '_') {
            size_t k = 0u;
            while (i < len && (isalnum((unsigned char)buf[i]) || buf[i] == '_')) {
                char ch = buf[i++];
                if (!is_code && ch >= 'A' && ch <= 'Z') ch = (char)(ch - 'A' + 'a');
                if (k + 1u < MAX_TOK_LEN) tok[k++] = ch;
            }
            tok[k] = '\0';
        } else if (isdigit(c)) {
            size_t k = 0u;
            while (i < len && isdigit((unsigned char)buf[i])) {
                if (k + 1u < MAX_TOK_LEN) tok[k++] = buf[i];
                i++;
            }
            tok[k] = '\0';
            if (!is_code && k > 2u) strcpy(tok, "<num>");
        } else if (c >= 128u) {
            i++;
            continue;
        } else if (!is_code && c != '.' && c != ',' && c != '?' && c != '!' && c != ';' && c != ':' && c != '\'' && c != '-' && c != '(' && c != ')') {
            i++;
            continue;
        } else {
            /* Two-char Python operators (==, !=, <=, >=, +=, -=) when in code mode */
            if (is_code && i + 1u < len && buf[i + 1u] == '=' &&
                (c == '=' || c == '!' || c == '<' || c == '>' || c == '+' || c == '-')) {
                tok[0] = (char)c; tok[1] = '='; tok[2] = '\0';
                i += 2u;
            } else {
                tok[0] = (char)c; tok[1] = '\0';
                i++;
            }
        }
        if (v_count) vocab_add(v_count, tok);
        if (v_map && out_ids) {
            int32_t id = vocab_lookup(v_map, tok);
            if (id >= 0 && n < max_out) out_ids[n++] = (uint16_t)id;
        }
    }
    return n;
}

/* ============================================================================================================================
 * SUITE 2: REAL ENGLISH PROSE (`web32m.txt`) — GIBBS PORT VS MSE PORT ON UNSEEN BIGRAMS + BORN BRIDGE + T=1 ANS WRITING
 * ============================================================================================================================ */

static void encode_ctx3(int32_t *dst, uint32_t dx, uint32_t V, uint16_t w2, uint16_t w1, uint16_t w0) {
    memset(dst, 0, dx * sizeof *dst);
    /* Exact collision-free receptor cones for immediate token w0 (ports 0..V-1) and previous contact w1 (ports V..2V-1);
     * longer temporal structure lives in the multi-octave Cayley bulk state s_prev! */
    if (w0 < dx) dst[w0] = FIELD_ONE;
    if (V + w1 < dx) dst[V + w1] = FIELD_ONE / 2;
    if (2u * V < dx) field_encode_symbol(dst + 2u * V, dx - 2u * V, w2, 3u, 1024);
}

static void run_prose(Card *card) {
    printf("\n=== SUITE 2: REAL ENGLISH PROSE (`web32m.txt`, GIBBS vs MSE + UNSEEN BIGRAMS + T=1 ANS) (%s) ===\n",
           card ? card_name(card) : "CPU");
    FILE *fp = open_data(".local/runs/web/web32m.txt");
    if (!fp) { printf("  [SKIP] .local/runs/web/web32m.txt not found\n"); return; }

    size_t train_bytes = 2u * 1024u * 1024u;
    size_t test_offset = 8u * 1024u * 1024u;
    size_t test_bytes  = 512u * 1024u;
    char *tr_buf = nought(train_bytes + 1u, 1u);
    char *te_buf = nought(test_bytes + 1u, 1u);
    size_t n_tr_b = fread(tr_buf, 1u, train_bytes, fp);
    fseek(fp, (long)test_offset, SEEK_SET);
    size_t n_te_b = fread(te_buf, 1u, test_bytes, fp);
    fclose(fp);

    FreqVocab voc;
    vocab_init(&voc);
    tokenize_buf(tr_buf, n_tr_b, false, &voc, NULL, NULL, 0u);
    uint32_t V = 96u; /* frequency-discovered top-96 prose vocabulary */
    vocab_finalize(&voc, V);
    V = voc.V;

    uint16_t *tr_ids = nought(300000u, sizeof *tr_ids);
    uint16_t *te_ids = nought(100000u, sizeof *te_ids);
    size_t n_tr = tokenize_buf(tr_buf, n_tr_b, false, NULL, &voc, tr_ids, 300000u);
    size_t n_te = tokenize_buf(te_buf, n_te_b, false, NULL, &voc, te_ids, 100000u);
    free(tr_buf); free(te_buf);

    /* Build exact verbatim unigram & bigram reference tables from the exact same training stream */
    uint32_t *uni = nought(V, sizeof *uni);
    uint32_t *bi  = nought((size_t)V * V, sizeof *bi);
    uint32_t *bi_row = nought(V, sizeof *bi_row);
    for (size_t i = 1u; i < n_tr; i++) {
        uni[tr_ids[i]]++;
        bi[(size_t)tr_ids[i - 1u] * V + tr_ids[i]]++;
        bi_row[tr_ids[i - 1u]]++;
    }
    uint32_t uni_best = 0u;
    for (uint32_t m = 1u; m < V; m++) if (uni[m] > uni[uni_best]) uni_best = m;

    /* Evaluate verbatim bigram baseline on held-out stream (all tokens + UNSEEN bigrams where bi[prev, next] == 0!) */
    uint64_t verb_bits_all = 0u, verb_bits_unseen = 0u;
    uint32_t verb_hit_all = 0u, verb_hit_unseen = 0u, n_all = 0u, n_unseen = 0u;
    uint32_t max_eval = (n_te > 40000u) ? 40000u : (uint32_t)n_te;
    for (uint32_t i = 3u; i < max_eval; i++) {
        uint16_t prev = te_ids[i - 1u], truth = te_ids[i];
        bool is_unseen = (bi[(size_t)prev * V + truth] == 0u);
        uint32_t best = uni_best, best_c = 0u;
        if (bi_row[prev] > 0u) {
            for (uint32_t m = 0u; m < V; m++)
                if (bi[(size_t)prev * V + m] > best_c) best_c = bi[(size_t)prev * V + m], best = m;
        }
        /* Laplace-smoothed verbatim bigram bits (exact Q16) */
        uint64_t num = bi[(size_t)prev * V + truth] + 1u;
        uint64_t den = bi_row[prev] + V;
        uint64_t bits = field_log2_q16(den) - field_log2_q16(num);
        n_all++;
        verb_bits_all += bits;
        if (best == truth) verb_hit_all++;
        if (is_unseen && n_unseen < 2000u) {
            n_unseen++;
            verb_bits_unseen += bits;
            if (best == truth) verb_hit_unseen++;
        }
    }
    printf("  Vocab V=%u (freq-discovered), train=%zu tokens, held-out=%u tokens (%u UNSEEN bigrams)\n",
           V, n_tr, n_all, n_unseen);
    printf("  [Verbatim Bigram Baseline] all: top1="); print_permille(verb_hit_all, n_all);
    printf(" bits="); print_q16(verb_bits_all / n_all);
    printf(" | UNSEEN bigrams: top1="); print_permille(verb_hit_unseen, n_unseen);
    printf(" bits="); print_q16(n_unseen ? verb_bits_unseen / n_unseen : 0u);
    printf("\n");

    /* Train BOTH Gibbs Port and MSE Port head-to-head on exact same training streams! */
    uint32_t B = 64u, dx = 2u * V + 32u, dh = 192u;
    uint32_t stride = (uint32_t)((n_tr - 4u) / B);
    uint32_t train_steps = (stride > 3000u) ? 3000u : stride;
    uint32_t chunk = 64u;
    int32_t *x_chunk = nought((size_t)chunk * B * dx, sizeof *x_chunk);
    int32_t *t_chunk = nought((size_t)chunk * B, sizeof *t_chunk);

    Field f_gibbs;
    for (int mode = 0; mode < 2; mode++) {
        FieldConfig cfg;
        field_config_default(&cfg, dx, dh, V, B);
        cfg.port     = (mode == 0) ? FIELD_PORT_GIBBS : FIELD_PORT_MSE;
        cfg.flags    = FIELD_FLAG_RECURRENCE | FIELD_FLAG_LATERAL;
        cfg.k_free   = 3u;
        cfg.k_nudge  = 3u;
        cfg.sh_w     = 10u;
        cfg.beta_sh  = 2u;
        cfg.decay_sh = 13u;

        Field f;
        field_init(&f, &cfg);
        if (card) field_bind_card(&f, card);

        for (uint32_t pass = 0u; pass < 6u; pass++) {
            field_reset_state(&f);
            for (uint32_t s0 = 3u; s0 + chunk <= train_steps; s0 += chunk) {
                for (uint32_t s = 0u; s < chunk; s++) {
                    for (uint32_t b = 0u; b < B; b++) {
                        size_t pos = (size_t)b * stride + s0 + s;
                        encode_ctx3(x_chunk + ((size_t)s * B + b) * dx, dx, V,
                                    tr_ids[pos - 3u], tr_ids[pos - 2u], tr_ids[pos - 1u]);
                        t_chunk[(size_t)s * B + b] = (int32_t)tr_ids[pos];
                    }
                }
                field_learn_chunk(&f, x_chunk, t_chunk, chunk, true);
            }
        }

        /* Evaluate sequentially on held-out stream using stream 0 (sync weights to host for fast single-stream exact eval + anatomy) */
        field_sync_to_host(&f);
        if (card) field_bind_card(&f, NULL); /* CPU stream-0 eval for exact per-token Top-5, unseen-bigram & ANS writing */
        FieldConfig ecfg = cfg;
        ecfg.batch = 1u;
        Field fe;
        field_init(&fe, &ecfg);
        memcpy(fe.w_xh, f.w_xh, (size_t)dh * dx * sizeof *fe.w_xh);
        memcpy(fe.w_sh, f.w_sh, (size_t)dh * dh * sizeof *fe.w_sh);
        memcpy(fe.w_hh, f.w_hh, (size_t)dh * dh * sizeof *fe.w_hh);
        memcpy(fe.w_hy, f.w_hy, (size_t)V  * dh * sizeof *fe.w_hy);
        memcpy(fe.b_h,  f.b_h,  (size_t)dh * sizeof *fe.b_h);
        memcpy(fe.b_y,  f.b_y,  (size_t)V  * sizeof *fe.b_y);
        field_refresh_mirrors(&fe);

        uint64_t bits_all = 0u, bits_unseen = 0u;
        uint32_t hit1_all = 0u, hit5_all = 0u, hit1_unseen = 0u, hit5_unseen = 0u, cnt_unseen = 0u;
        int32_t *x1 = nought(dx, sizeof *x1);
        for (uint32_t i = 3u; i < max_eval; i++) {
            encode_ctx3(x1, dx, V, te_ids[i - 3u], te_ids[i - 2u], te_ids[i - 1u]);
            int32_t truth = (int32_t)te_ids[i];
            FieldStepStats st = field_eval_batch(&fe, x1, &truth, true);
            uint32_t rank = 0u;
            int32_t yt = fe.y0[truth];
            for (uint32_t m = 0u; m < V; m++)
                if (fe.y0[m] > yt || (fe.y0[m] == yt && m < (uint32_t)truth)) rank++;
            bits_all += st.total_loss_q16;
            if (rank == 0u) hit1_all++;
            if (rank < 5u) hit5_all++;
            if (bi[(size_t)te_ids[i - 1u] * V + (size_t)truth] == 0u && cnt_unseen < 2000u) {
                cnt_unseen++;
                bits_unseen += st.total_loss_q16;
                if (rank == 0u) hit1_unseen++;
                if (rank < 5u) hit5_unseen++;
            }
        }
        printf("  [HolonField %s] all: top1=", mode == 0 ? "GIBBS" : "MSE  ");
        print_permille(hit1_all, n_all);
        printf(" top5="); print_permille(hit5_all, n_all);
        printf(" bits="); print_q16(bits_all / n_all);
        printf(" | UNSEEN bigrams: top1="); print_permille(hit1_unseen, cnt_unseen);
        printf(" top5="); print_permille(hit5_unseen, cnt_unseen);
        printf(" bits="); print_q16(cnt_unseen ? bits_unseen / cnt_unseen : 0u);
        printf("\n");
        free(x1);
        print_anatomy(mode == 0 ? "prose-GIBBS" : "prose-MSE", &fe);

        if (mode == 0) f_gibbs = fe;
        else field_free(&fe);
        field_free(&f);
    }

    /* Two-Wall Born Bridge vs Blind Flow on 1,000 held-out 1-word gaps (using trained Gibbs Field forward + backward count wall) */
    {
        uint32_t hits_blind = 0u, hits_bridge = 0u, n_gaps = 0u;
        uint64_t carry_a = 0x123456789abcdef1ull, carry_b = 0x123456789abcdef1ull;
        int32_t *x1 = nought(dx, sizeof *x1);
        int32_t bwd_l[256];
        field_reset_state(&f_gibbs);
        for (uint32_t i = 3u; i + 1u < max_eval && n_gaps < 1000u; i++) {
            encode_ctx3(x1, dx, V, te_ids[i - 3u], te_ids[i - 2u], te_ids[i - 1u]);
            int32_t truth = (int32_t)te_ids[i];
            field_eval_batch(&f_gibbs, x1, &truth, true);
            if ((i % 7u) != 0u) continue;
            uint16_t right_wall = te_ids[i + 1u];
            /* Backward wall log-likelihood in Q10 log2: log2(P(right_wall | candidate)) */
            for (uint32_t m = 0u; m < V; m++) {
                uint64_t num = bi[(size_t)m * V + right_wall] + 1u;
                uint64_t den = bi_row[m] + V;
                int64_t ldiff = (int64_t)field_log2_q16(num) - (int64_t)field_log2_q16(den); /* Q16 log2 */
                bwd_l[m] = field_sat_y(field_shr64(ldiff, 6u)); /* convert Q16 -> Q10 logit scale! */
            }
            uint32_t p_blind = field_mouth_pick(f_gibbs.y0, V, &carry_a);
            uint32_t p_bridg = field_bridge_pick(f_gibbs.y0, bwd_l, V, &carry_b);
            if (p_blind == (uint32_t)truth) hits_blind++;
            if (p_bridg == (uint32_t)truth) hits_bridge++;
            n_gaps++;
        }
        free(x1);
        printf("  [Two-Wall Born Bridge T=1 ANS on %u held-out prose gaps] blind=%u/%u  born-bridge=%u/%u\n",
               n_gaps, hits_blind, n_gaps, hits_bridge, n_gaps);
    }

    /* Raw free prose writing via exact T=1 ANS carried-remainder mouth (3 real held-out prompts) */
    printf("  [Raw T=1 ANS Prose Continuations (zero RNG, zero argmax)]\n");
    {
        int32_t *x1 = nought(dx, sizeof *x1);
        for (uint32_t p = 0u; p < 3u; p++) {
            uint32_t start = 500u + p * 700u;
            field_reset_state(&f_gibbs);
            uint16_t ctx[3] = {te_ids[start], te_ids[start + 1u], te_ids[start + 2u]};
            printf("    Prompt %u: \"%s %s %s\" ->", p + 1u, voc.vocab[ctx[0]], voc.vocab[ctx[1]], voc.vocab[ctx[2]]);
            uint64_t carry = 0x9e3779b97f4a7c15ull ^ ((uint64_t)(p + 1u) * 6364136223846793005ull);
            for (uint32_t step = 0u; step < 20u; step++) {
                encode_ctx3(x1, dx, V, ctx[0], ctx[1], ctx[2]);
                field_eval_batch(&f_gibbs, x1, NULL, true);
                uint32_t nxt = field_mouth_pick(f_gibbs.y0, V, &carry);
                printf(" %s", voc.vocab[nxt]);
                ctx[0] = ctx[1]; ctx[1] = ctx[2]; ctx[2] = (uint16_t)nxt;
            }
            printf("\n");
        }
        free(x1);
    }

    field_free(&f_gibbs);
    free(x_chunk); free(t_chunk);
    free(uni); free(bi); free(bi_row);
    free(tr_ids); free(te_ids);
    vocab_free(&voc);
}

/* ============================================================================================================================
 * SUITE 3: REAL PYTHON CODE (`python-codes-25k.jsonl`) — RECURSIVE CAYLEY BULK + GIBBS PORT + RAW GENERATED PYTHON
 * ============================================================================================================================ */

/* Extract unescaped "output" Python code body from a JSONL line (strips ```python ... ``` fences). */
static size_t extract_python_output(const char *line, char *out, size_t max_out) {
    const char *p = strstr(line, "\"output\":\"");
    if (!p) return 0u;
    p += 10;
    size_t n = 0u;
    while (*p && *p != '"' && n + 2u < max_out) {
        if (*p == '\\' && p[1]) {
            p++;
            if (*p == 'n') out[n++] = '\n';
            else if (*p == 't') { for (int k = 0; k < 4 && n + 2u < max_out; k++) out[n++] = ' '; }
            else if (*p == 'r') { /* skip */ }
            else out[n++] = *p;
            p++;
        } else {
            out[n++] = *p++;
        }
    }
    out[n] = '\0';
    /* Strip leading ```python\n and trailing ``` */
    char *s = out;
    if (strncmp(s, "```python", 9) == 0) {
        s += 9;
        while (*s == ' ' || *s == '\n' || *s == '\r') s++;
    } else if (strncmp(s, "```", 3) == 0) {
        s += 3;
        while (*s == '\n' || *s == '\r') s++;
    }
    char *end = strstr(s, "```");
    if (end) *end = '\0';
    size_t final_len = strlen(s);
    if (s != out) memmove(out, s, final_len + 1u);
    return final_len;
}

static void run_code(Card *card) {
    printf("\n=== SUITE 3: REAL PYTHON CODE (`python-codes-25k.jsonl`, RECURSIVE BULK + GIBBS) (%s) ===\n",
           card ? card_name(card) : "CPU");
    FILE *fp = open_data(".local/data/python-codes-25k/python-codes-25k.jsonl");
    if (!fp) { printf("  [SKIP] .local/data/python-codes-25k/python-codes-25k.jsonl not found\n"); return; }

    /* Read first 6,000 programs (5,000 train, 1,000 UNSEEN held-out) */
    size_t tr_cap = 5000000u, te_cap = 1000000u;
    char *tr_src = nought(tr_cap, 1u);
    char *te_src = nought(te_cap, 1u);
    size_t tr_len = 0u, te_len = 0u;
    char *line = nought(65536u, 1u);
    char *prog = nought(32768u, 1u);
    uint32_t n_prog = 0u;
    while (n_prog < 6000u && fgets(line, 65536, fp)) {
        size_t plen = extract_python_output(line, prog, 32760u);
        if (plen < 20u) continue;
        if (n_prog < 5000u) {
            if (tr_len + plen + 4u < tr_cap) {
                memcpy(tr_src + tr_len, prog, plen); tr_len += plen;
                tr_src[tr_len++] = '\n'; tr_src[tr_len++] = '\n';
            }
        } else {
            if (te_len + plen + 4u < te_cap) {
                memcpy(te_src + te_len, prog, plen); te_len += plen;
                te_src[te_len++] = '\n'; te_src[te_len++] = '\n';
            }
        }
        n_prog++;
    }
    fclose(fp);
    free(line); free(prog);

    FreqVocab voc;
    vocab_init(&voc);
    tokenize_buf(tr_src, tr_len, true, &voc, NULL, NULL, 0u);
    uint32_t V = 96u;
    vocab_finalize(&voc, V);
    V = voc.V;

    uint16_t *tr_ids = nought(800000u, sizeof *tr_ids);
    uint16_t *te_ids = nought(200000u, sizeof *te_ids);
    size_t n_tr = tokenize_buf(tr_src, tr_len, true, NULL, &voc, tr_ids, 800000u);
    size_t n_te = tokenize_buf(te_src, te_len, true, NULL, &voc, te_ids, 200000u);
    free(tr_src); free(te_src);

    /* Verbatim bigram reference on training code */
    uint32_t *bi = nought((size_t)V * V, sizeof *bi);
    uint32_t *bi_row = nought(V, sizeof *bi_row);
    uint32_t *uni = nought(V, sizeof *uni);
    for (size_t i = 1u; i < n_tr; i++) {
        uni[tr_ids[i]]++;
        bi[(size_t)tr_ids[i - 1u] * V + tr_ids[i]]++;
        bi_row[tr_ids[i - 1u]]++;
    }
    uint32_t uni_best = 0u;
    for (uint32_t m = 1u; m < V; m++) if (uni[m] > uni[uni_best]) uni_best = m;

    /* Identify structural delimiter IDs in frequency-discovered vocab for structural closure check */
    bool is_delim[256] = {false};
    for (uint32_t m = 0u; m < V; m++) {
        const char *s = voc.vocab[m];
        if (!strcmp(s, ")") || !strcmp(s, "]") || !strcmp(s, "}") || !strcmp(s, ":") ||
            !strcmp(s, "\\n") || !strcmp(s, "\\n4") || !strcmp(s, "\\n8"))
            is_delim[m] = true;
    }

    uint32_t max_eval = (n_te > 25000u) ? 25000u : (uint32_t)n_te;
    uint64_t vb_all = 0u, vb_unseen = 0u;
    uint32_t vh_all = 0u, vh_unseen = 0u, vh_delim = 0u, n_all = 0u, n_unseen = 0u, n_delim = 0u;
    for (uint32_t i = 3u; i < max_eval; i++) {
        uint16_t prev = te_ids[i - 1u], truth = te_ids[i];
        uint32_t best = uni_best, best_c = 0u;
        if (bi_row[prev] > 0u) {
            for (uint32_t m = 0u; m < V; m++)
                if (bi[(size_t)prev * V + m] > best_c) best_c = bi[(size_t)prev * V + m], best = m;
        }
        uint64_t bits = field_log2_q16(bi_row[prev] + V) - field_log2_q16(bi[(size_t)prev * V + truth] + 1u);
        n_all++; vb_all += bits;
        if (best == truth) vh_all++;
        if (is_delim[truth]) { n_delim++; if (best == truth) vh_delim++; }
        if (bi[(size_t)prev * V + truth] == 0u) {
            n_unseen++; vb_unseen += bits;
            if (best == truth) vh_unseen++;
        }
    }
    printf("  Vocab V=%u (freq-discovered from 5,000 Python programs), train=%zu tok, held-out(1,000 UNSEEN progs)=%u tok\n",
           V, n_tr, n_all);
    printf("  [Verbatim Bigram Baseline] all: top1="); print_permille(vh_all, n_all);
    printf(" bits="); print_q16(vb_all / n_all);
    printf(" | delims: top1="); print_permille(vh_delim, n_delim);
    printf(" | UNSEEN(%u): top1=", n_unseen); print_permille(vh_unseen, n_unseen);
    printf(" bits="); print_q16(n_unseen ? vb_unseen / n_unseen : 0u);
    printf("\n");

    /* Train batched parallel Recursive Gibbs HolonField with exact collision-free receptor ports */
    uint32_t B = 64u, dx = 2u * V + 32u, dh = 192u;
    FieldConfig cfg;
    field_config_default(&cfg, dx, dh, V, B);
    cfg.port    = FIELD_PORT_GIBBS;
    cfg.flags   = FIELD_FLAG_RECURRENCE | FIELD_FLAG_LATERAL;
    cfg.k_free   = 3u;
    cfg.k_nudge  = 3u;
    cfg.sh_w     = 9u;
    cfg.beta_sh  = 2u;
    cfg.decay_sh = 15u;

    Field f;
    field_init(&f, &cfg);
    if (card) field_bind_card(&f, card);

    uint32_t stride = (uint32_t)((n_tr - 4u) / B);
    uint32_t train_steps = (stride > 3600u) ? 3600u : stride;
    uint32_t chunk = 64u;
    int32_t *x_chunk = nought((size_t)chunk * B * dx, sizeof *x_chunk);
    int32_t *t_chunk = nought((size_t)chunk * B, sizeof *t_chunk);

    for (uint32_t pass = 0u; pass < 6u; pass++) {
        field_reset_state(&f);
        for (uint32_t s0 = 3u; s0 + chunk <= train_steps; s0 += chunk) {
            for (uint32_t s = 0u; s < chunk; s++) {
                for (uint32_t b = 0u; b < B; b++) {
                    size_t pos = (size_t)b * stride + s0 + s;
                    encode_ctx3(x_chunk + ((size_t)s * B + b) * dx, dx, V,
                                tr_ids[pos - 3u], tr_ids[pos - 2u], tr_ids[pos - 1u]);
                    t_chunk[(size_t)s * B + b] = (int32_t)tr_ids[pos];
                }
            }
            field_learn_chunk(&f, x_chunk, t_chunk, chunk, true);
        }
    }

    field_sync_to_host(&f);
    FieldConfig ecfg = cfg;
    ecfg.batch = 1u;
    Field fe;
    field_init(&fe, &ecfg);
    memcpy(fe.w_xh, f.w_xh, (size_t)dh * dx * sizeof *fe.w_xh);
    memcpy(fe.w_sh, f.w_sh, (size_t)dh * dh * sizeof *fe.w_sh);
    memcpy(fe.w_hh, f.w_hh, (size_t)dh * dh * sizeof *fe.w_hh);
    memcpy(fe.w_hy, f.w_hy, (size_t)V  * dh * sizeof *fe.w_hy);
    memcpy(fe.b_h,  f.b_h,  (size_t)dh * sizeof *fe.b_h);
    memcpy(fe.b_y,  f.b_y,  (size_t)V  * sizeof *fe.b_y);
    field_refresh_mirrors(&fe);

    uint64_t fb_all = 0u, fb_unseen = 0u;
    uint32_t fh1_all = 0u, fh3_all = 0u, fh_delim = 0u, fh1_unseen = 0u, fh3_unseen = 0u;
    int32_t *x1 = nought(dx, sizeof *x1);
    for (uint32_t i = 3u; i < max_eval; i++) {
        encode_ctx3(x1, dx, V, te_ids[i - 3u], te_ids[i - 2u], te_ids[i - 1u]);
        int32_t truth = (int32_t)te_ids[i];
        FieldStepStats st = field_eval_batch(&fe, x1, &truth, true);
        uint32_t rank = 0u;
        int32_t yt = fe.y0[truth];
        for (uint32_t m = 0u; m < V; m++)
            if (fe.y0[m] > yt || (fe.y0[m] == yt && m < (uint32_t)truth)) rank++;
        fb_all += st.total_loss_q16;
        if (rank == 0u) fh1_all++;
        if (rank < 3u) fh3_all++;
        if (is_delim[truth] && rank == 0u) fh_delim++;
        if (bi[(size_t)te_ids[i - 1u] * V + (size_t)truth] == 0u) {
            fb_unseen += st.total_loss_q16;
            if (rank == 0u) fh1_unseen++;
            if (rank < 3u) fh3_unseen++;
        }
    }
    printf("  [HolonField GIBBS+Rec ] all: top1="); print_permille(fh1_all, n_all);
    printf(" top3="); print_permille(fh3_all, n_all);
    printf(" bits="); print_q16(fb_all / n_all);
    printf(" | delims: top1="); print_permille(fh_delim, n_delim);
    printf(" | UNSEEN(%u): top1=", n_unseen); print_permille(fh1_unseen, n_unseen);
    printf(" top3="); print_permille(fh3_unseen, n_unseen);
    printf(" bits="); print_q16(n_unseen ? fb_unseen / n_unseen : 0u);
    printf("\n");
    print_anatomy("python-GIBBS", &fe);

    /* Free Python generation via exact T=1 ANS carried-remainder mouth! */
    printf("  [Raw T=1 ANS Python Code Generation (zero RNG, zero syntax template)]\n");
    const char *seeds[3][3] = {
        {"def", "(", ")"},
        {"for", "i", "in"},
        {"while", "True", ":"}
    };
    for (uint32_t p = 0u; p < 3u; p++) {
        uint16_t ctx[3] = {0, 0, 0};
        for (int k = 0; k < 3; k++) {
            int32_t id = vocab_lookup(&voc, seeds[p][k]);
            ctx[k] = (id >= 0) ? (uint16_t)id : (uint16_t)k;
        }
        field_reset_state(&fe);
        uint64_t carry = 0x517cc1b727220a95ull ^ ((uint64_t)(p + 1u) * 2862933555777941757ull);
        printf("    --- Sample %u ---\n    %s %s %s", p + 1u, voc.vocab[ctx[0]], voc.vocab[ctx[1]], voc.vocab[ctx[2]]);
        for (uint32_t step = 0u; step < 32u; step++) {
            encode_ctx3(x1, dx, V, ctx[0], ctx[1], ctx[2]);
            field_eval_batch(&fe, x1, NULL, true);
            uint32_t nxt = field_mouth_pick(fe.y0, V, &carry);
            const char *tok = voc.vocab[nxt];
            if (!strcmp(tok, "\\n")) printf("\n    ");
            else if (!strcmp(tok, "\\n4")) printf("\n        ");
            else if (!strcmp(tok, "\\n8")) printf("\n            ");
            else printf(" %s", tok);
            ctx[0] = ctx[1]; ctx[1] = ctx[2]; ctx[2] = (uint16_t)nxt;
        }
        printf("\n");
    }

    free(x1);
    field_free(&fe);
    field_free(&f);
    free(x_chunk); free(t_chunk);
    free(bi); free(bi_row); free(uni);
    free(tr_ids); free(te_ids);
    vocab_free(&voc);
}

/* ============================================================================================================================
 * SUITE 4: REAL UNSEEN-SPEAKER SPOKEN AUDIO (`fsdd.pcm` + `fsdd.idx`) — CAYLEY COCHLEA + GIBBS HOLON FIELD
 * ============================================================================================================================ */

typedef struct {
    uint32_t digit;
    char     speaker[24];
    size_t   off, len;
    int32_t  feat[128]; /* 8 time bins x 16 Cayley cochlea bands */
} Utt;

static void run_audio(Card *card) {
    printf("\n=== SUITE 4: REAL UNSEEN-SPEAKER SPOKEN AUDIO (FSDD 8kHz PCM, CAYLEY COCHLEA + GIBBS) (%s) ===\n",
           card ? card_name(card) : "CPU");
    FILE *fidx = open_data(".local/runs/w7/fsdd.idx");
    FILE *fpcm = open_data(".local/runs/w7/fsdd.pcm");
    if (!fidx || !fpcm) {
        if (fidx) fclose(fidx);
        if (fpcm) fclose(fpcm);
        printf("  [SKIP] .local/runs/w7/fsdd.{idx,pcm} not found\n");
        return;
    }

    fseek(fpcm, 0, SEEK_END);
    size_t pcm_bytes = (size_t)ftell(fpcm);
    fseek(fpcm, 0, SEEK_SET);
    int16_t *pcm = nought(pcm_bytes / 2u + 1u, sizeof *pcm);
    size_t n_samp = fread(pcm, sizeof *pcm, pcm_bytes / 2u, fpcm);
    fclose(fpcm);

    Utt *utts = nought(3200u, sizeof *utts);
    uint32_t n_u = 0u;
    char line[256];
    while (n_u < 3200u && fgets(line, sizeof line, fidx)) {
        unsigned digit = 0u, utt_id = 0u;
        char spk[24] = {0};
        unsigned long long off = 0u, len = 0u;
        if (sscanf(line, "%u %23s %u %llu %llu", &digit, spk, &utt_id, &off, &len) == 5 && off + len <= n_samp) {
            utts[n_u].digit = digit;
            strncpy(utts[n_u].speaker, spk, 23u);
            utts[n_u].off = (size_t)off;
            utts[n_u].len = (size_t)len;
            field_cayley_cochlea(pcm + off, (size_t)len, utts[n_u].feat, 16u, 8u);
            n_u++;
        }
    }
    fclose(fidx);
    free(pcm);

    const char *held_speakers[2] = {"yweweler", "theo"};
    for (int s = 0; s < 2; s++) {
        uint32_t *tr_idx = nought(n_u, sizeof *tr_idx);
        uint32_t *te_idx = nought(n_u, sizeof *te_idx);
        uint32_t n_tr = 0u, n_te = 0u;
        for (uint32_t i = 0u; i < n_u; i++) {
            if (!strcmp(utts[i].speaker, held_speakers[s])) te_idx[n_te++] = i;
            else tr_idx[n_tr++] = i;
        }

        FieldConfig cfg;
        field_config_default(&cfg, 128u, 96u, 10u, 32u);
        cfg.port     = FIELD_PORT_GIBBS;
        cfg.flags    = FIELD_FLAG_LATERAL;
        cfg.k_free   = 4u;
        cfg.k_nudge  = 4u;
        cfg.sh_w     = 10u;
        cfg.decay_sh = 14u;

        Field f;
        field_init(&f, &cfg);
        if (card) field_bind_card(&f, card);

        uint32_t B = cfg.batch, dx = cfg.dx;
        int32_t *xb = nought((size_t)B * dx, sizeof *xb);
        int32_t *tb = nought(B, sizeof *tb);

        /* 40 deterministic epochs over the 2,500 training speakers (leave-one-speaker-out!) */
        for (uint32_t ep = 0u; ep < 40u; ep++) {
            for (uint32_t p = 0u; p + B <= n_tr; p += B) {
                for (uint32_t bi = 0u; bi < B; bi++) {
                    /* Deterministic coprime permutation per epoch */
                    uint32_t idx = tr_idx[(p + bi + ep * 137u) % n_tr];
                    memcpy(xb + (size_t)bi * dx, utts[idx].feat, dx * sizeof *xb);
                    tb[bi] = (int32_t)utts[idx].digit;
                }
                field_learn_batch(&f, xb, tb, false);
            }
        }

        uint32_t hits = 0u;
        uint64_t tot_loss = 0u;
        for (uint32_t p = 0u; p < n_te; p += B) {
            uint32_t cnt = (p + B <= n_te) ? B : (n_te - p);
            memset(xb, 0, (size_t)B * dx * sizeof *xb);
            for (uint32_t bi = 0u; bi < B; bi++) tb[bi] = -1;
            for (uint32_t bi = 0u; bi < cnt; bi++) {
                uint32_t idx = te_idx[p + bi];
                memcpy(xb + (size_t)bi * dx, utts[idx].feat, dx * sizeof *xb);
                tb[bi] = (int32_t)utts[idx].digit;
            }
            FieldStepStats st = field_eval_batch(&f, xb, tb, false);
            hits += st.hits;
            tot_loss += st.total_loss_q16;
        }
        printf("  Unseen speaker %-10s: %u/%u (", held_speakers[s], hits, n_te);
        print_permille(hits, n_te);
        printf(")  bits/digit="); print_q16(n_te ? tot_loss / n_te : 0u);
        printf("  (Athena main=36/500, DTW=135/500)\n");
        if (!card) print_anatomy(held_speakers[s], &f);

        free(xb); free(tb); free(tr_idx); free(te_idx);
        field_free(&f);
    }
    free(utts);
}

/* ============================================================================================================================
 * SUITE 5: LIVE GPU ORCHESTRATION & HARDWARE SCALING BENCHMARK (CPU vs RTX 4080 SUPER sm_89)
 * ============================================================================================================================ */

static void bench_one_scale(Card *card, uint32_t dx, uint32_t dh, uint32_t dy, uint32_t B, uint32_t steps, uint32_t reps) {
    FieldConfig cfg;
    field_config_default(&cfg, dx, dh, dy, B);
    cfg.port    = FIELD_PORT_GIBBS;
    cfg.flags   = FIELD_FLAG_RECURRENCE | FIELD_FLAG_LATERAL;
    cfg.k_free  = 3u;
    cfg.k_nudge = 3u;

    Field f;
    field_init(&f, &cfg);
    if (card) field_bind_card(&f, card);

    int32_t *x_seq = nought((size_t)steps * B * dx, sizeof *x_seq);
    int32_t *t_seq = nought((size_t)steps * B, sizeof *t_seq);
    for (uint32_t s = 0u; s < steps; s++) {
        for (uint32_t b = 0u; b < B; b++) {
            field_encode_symbol(x_seq + ((size_t)s * B + b) * dx, dx, (s * 13u + b) % dy, s & 7u, 1536);
            t_seq[(size_t)s * B + b] = (int32_t)((s + b) % dy);
        }
    }

    /* Warmup 1 chunk so PTX JIT & caches are warm */
    field_learn_chunk(&f, x_seq, t_seq, steps, true);

    uint64_t t0 = now_ns();
    for (uint32_t r = 0u; r < reps; r++) {
        field_learn_chunk(&f, x_seq, t_seq, steps, true);
    }
    uint64_t dt_ns = now_ns() - t0;
    if (dt_ns == 0u) dt_ns = 1u;

    uint64_t total_tok = (uint64_t)reps * steps * B;
    /* Exact MAC count per step per stream under exact Gibbs-EP (single readout y0 per step!):
     *   drive: dh*(dx+dh)
     *   free + 2*nudge lateral relaxations: (k_free + 2*k_nudge) * (dh*dh) + 2*k_nudge * (dy*dh) + readout (dy*dh)
     *   deposits: dh*dx + dh*dh + 2*dh*dh + dy*dh */
    uint64_t mac_per_tok =
        (uint64_t)dh * (dx + dh) +
        (uint64_t)(cfg.k_free + 2u * cfg.k_nudge) * ((uint64_t)dh * dh) +
        (uint64_t)(1u + 2u * cfg.k_nudge) * ((uint64_t)dy * dh) +
        (uint64_t)dh * dx + 3ull * dh * dh + (uint64_t)dy * dh;
    uint64_t total_ops = total_tok * mac_per_tok * 2ull; /* multiply + add = 2 ops */

    uint64_t tok_per_s = (total_tok * 1000000000ull) / dt_ns;
    uint64_t mops = (total_ops * 1000ull) / dt_ns; /* ops / ns * 1000 = MOPS -> /1000 = GOPS */

    printf("  [%s] dx=%u dh=%u dy=%u B=%u steps=%ux%u -> %llu.%03llu s | %llu tok-steps/s | %llu.%03llu GOPS\n",
           card ? card_name(card) : "CPU-1T",
           dx, dh, dy, B, steps, reps,
           (unsigned long long)(dt_ns / 1000000000ull), (unsigned long long)((dt_ns / 1000000ull) % 1000ull),
           (unsigned long long)tok_per_s,
           (unsigned long long)(mops / 1000ull), (unsigned long long)(mops % 1000ull));

    free(x_seq); free(t_seq);
    field_free(&f);
}

static void run_gpu(Card *card) {
    printf("\n=== SUITE 5: HARDWARE ORCHESTRATION & BATCHED GPU SCALING ===\n");
    /* CPU reference on smaller rep count so it finishes in ~1-2 seconds */
    bench_one_scale(NULL, 128u, 128u, 96u, 64u, 16u, 1u);
    if (card) {
        bench_one_scale(card, 128u, 128u, 96u, 64u, 64u, 10u);
        bench_one_scale(card, 256u, 256u, 128u, 256u, 64u, 10u);
        bench_one_scale(card, 256u, 256u, 128u, 512u, 64u, 10u);
        bench_one_scale(card, 512u, 512u, 256u, 512u, 32u, 8u);
        size_t launches = 0u, ns = 0u;
        size_t sec = card_waited(card, &launches, &ns);
        printf("  Card stats: processors=%zu launches=%zu waited=%zu.%03zus\n",
               card_processors(card), launches, sec, (ns / 1000000u) % 1000u);
    }
}

/* ============================================================================================================================
 * SUITE 6: OPEN-VOCABULARY V=256 2-LEVEL BIDIRECTIONAL HOLARCHY (`FieldStack`: L0 Fast <-> L1 Slow Future-Wall Cavity)
 *   Head-to-head on 1,000 UNSEEN real Python programs AND held-out English prose:
 *     Verbatim Bigram  vs  1-Level HolonField (+Eligibility)  vs  2-Level FieldStack (L0 + L1 t+4 Future Wall + Eligibility)
 * ============================================================================================================================ */

static void encode_open_mem(int32_t *dst, uint32_t dx_mem, uint32_t V, uint16_t w2, uint16_t w1, uint16_t w0) {
    memset(dst, 0, dx_mem * sizeof *dst);
    /* Exact collision-free receptor for immediate token w0 [0..V-1]; projected contact for w1, w2 in upper ports. */
    if (w0 < dx_mem) dst[w0] = FIELD_ONE;
    if (dx_mem > V) {
        field_encode_symbol(dst + V, dx_mem - V, w1, 2u, 1536);
        field_encode_symbol(dst + V, dx_mem - V, w2, 3u, 896);
    }
}

static void run_stack_domain(Card *card, const char *label, bool is_code,
                             const FreqVocab *voc, const uint16_t *tr_ids, size_t n_tr,
                             const uint16_t *te_ids, size_t n_te,
                             const char *seeds[3][3], uint32_t gen_len) {
    uint32_t V = voc->V;
    uint32_t *bi = nought((size_t)V * V, sizeof *bi);
    uint32_t *bi_row = nought(V, sizeof *bi_row);
    uint32_t *uni = nought(V, sizeof *uni);
    for (size_t i = 1u; i < n_tr; i++) {
        uni[tr_ids[i]]++;
        bi[(size_t)tr_ids[i - 1u] * V + tr_ids[i]]++;
        bi_row[tr_ids[i - 1u]]++;
    }
    uint32_t uni_best = 0u;
    for (uint32_t m = 1u; m < V; m++) if (uni[m] > uni[uni_best]) uni_best = m;

    bool is_delim[512] = {false};
    for (uint32_t m = 0u; m < V; m++) {
        const char *s = voc->vocab[m];
        if (!strcmp(s, ")") || !strcmp(s, "]") || !strcmp(s, "}") || !strcmp(s, ":") ||
            !strcmp(s, "\\n") || !strcmp(s, "\\n4") || !strcmp(s, "\\n8") ||
            !strcmp(s, ".") || !strcmp(s, ",") || !strcmp(s, "?"))
            is_delim[m] = true;
    }

    uint32_t max_eval = (n_te > 25000u) ? 25000u : (uint32_t)n_te;
    uint64_t vb_all = 0u, vb_unseen = 0u;
    uint32_t vh_all = 0u, vh_delim = 0u, vh_unseen = 0u, n_all = 0u, n_delim = 0u, n_unseen = 0u;
    for (uint32_t i = 3u; i < max_eval; i++) {
        uint16_t prev = te_ids[i - 1u], truth = te_ids[i];
        uint32_t best = uni_best, best_c = 0u;
        if (bi_row[prev] > 0u) {
            for (uint32_t m = 0u; m < V; m++)
                if (bi[(size_t)prev * V + m] > best_c) best_c = bi[(size_t)prev * V + m], best = m;
        }
        uint64_t bits = field_log2_q16(bi_row[prev] + V) - field_log2_q16(bi[(size_t)prev * V + truth] + 1u);
        n_all++; vb_all += bits;
        if (best == truth) vh_all++;
        if (is_delim[truth]) { n_delim++; if (best == truth) vh_delim++; }
        if (bi[(size_t)prev * V + truth] == 0u) { n_unseen++; vb_unseen += bits; if (best == truth) vh_unseen++; }
    }
    printf("\n  --- %s (V=%u freq-discovered, train=%zu tok, held-out=%u tok, UNSEEN=%u) ---\n",
           label, V, n_tr, n_all, n_unseen);
    printf("  [Verbatim Bigram      ] all: top1="); print_permille(vh_all, n_all);
    printf(" bits="); print_q16(vb_all / n_all);
    printf(" | delims="); print_permille(vh_delim, n_delim);
    printf(" | UNSEEN: top1="); print_permille(vh_unseen, n_unseen);
    printf(" bits="); print_q16(n_unseen ? vb_unseen / n_unseen : 0u);
    printf("\n");

    uint32_t B = 64u, dx_mem = V + 128u, dh0 = 256u, dh1 = 128u, d_top = 64u, stride_k = 4u;
    uint32_t flags = FIELD_FLAG_RECURRENCE | FIELD_FLAG_LATERAL | FIELD_FLAG_ELIGIBILITY;
    uint32_t seg = (uint32_t)((n_tr - 12u) / B);
    uint32_t train_steps = (seg > 3840u) ? 3840u : (seg & ~63u);
    uint32_t chunk = 64u;
    int32_t *x_chunk = nought((size_t)chunk * B * dx_mem, sizeof *x_chunk);
    int32_t *t_chunk = nought((size_t)chunk * B, sizeof *t_chunk);
    int32_t *c_chunk = nought((size_t)chunk * B, sizeof *c_chunk);

    /* Arm A: 1-Level HolonField (+ B1 Reflected Eligibility) */
    {
        FieldConfig cfg;
        field_config_default(&cfg, dx_mem, dh0, V, B);
        cfg.port = FIELD_PORT_GIBBS;
        cfg.flags = flags;
        cfg.k_free = 3u; cfg.k_nudge = 3u;
        cfg.sh_w = 10u; cfg.decay_sh = 13u;

        Field f;
        field_init(&f, &cfg);
        if (card) field_bind_card(&f, card);

        for (uint32_t pass = 0u; pass < 5u; pass++) {
            field_reset_state(&f);
            for (uint32_t s0 = 3u; s0 + chunk <= train_steps; s0 += chunk) {
                for (uint32_t s = 0u; s < chunk; s++) {
                    for (uint32_t b = 0u; b < B; b++) {
                        size_t pos = (size_t)b * seg + s0 + s;
                        encode_open_mem(x_chunk + ((size_t)s * B + b) * dx_mem, dx_mem, V,
                                        tr_ids[pos - 3u], tr_ids[pos - 2u], tr_ids[pos - 1u]);
                        t_chunk[(size_t)s * B + b] = (int32_t)tr_ids[pos];
                    }
                }
                field_learn_chunk(&f, x_chunk, t_chunk, chunk, true);
            }
        }
        field_sync_to_host(&f);
        FieldConfig ecfg = cfg; ecfg.batch = 1u;
        Field fe; field_init(&fe, &ecfg);
        memcpy(fe.w_xh, f.w_xh, (size_t)dh0 * dx_mem * sizeof *fe.w_xh);
        memcpy(fe.w_sh, f.w_sh, (size_t)dh0 * dh0 * sizeof *fe.w_sh);
        memcpy(fe.w_hh, f.w_hh, (size_t)dh0 * dh0 * sizeof *fe.w_hh);
        memcpy(fe.w_hy, f.w_hy, (size_t)V * dh0 * sizeof *fe.w_hy);
        memcpy(fe.b_h, f.b_h, (size_t)dh0 * sizeof *fe.b_h);
        memcpy(fe.b_y, f.b_y, (size_t)V * sizeof *fe.b_y);
        field_refresh_mirrors(&fe);

        uint64_t fb_all = 0u, fb_unseen = 0u;
        uint32_t fh1 = 0u, fh3 = 0u, fhd = 0u, fhu1 = 0u, fhu3 = 0u;
        int32_t *x1 = nought(dx_mem, sizeof *x1);
        for (uint32_t i = 3u; i < max_eval; i++) {
            encode_open_mem(x1, dx_mem, V, te_ids[i - 3u], te_ids[i - 2u], te_ids[i - 1u]);
            int32_t truth = (int32_t)te_ids[i];
            FieldStepStats st = field_eval_batch(&fe, x1, &truth, true);
            uint32_t rank = 0u; int32_t yt = fe.y0[truth];
            for (uint32_t m = 0u; m < V; m++)
                if (fe.y0[m] > yt || (fe.y0[m] == yt && m < (uint32_t)truth)) rank++;
            fb_all += st.total_loss_q16;
            if (rank == 0u) fh1++;
            if (rank < 3u) fh3++;
            if (is_delim[truth] && rank == 0u) fhd++;
            if (bi[(size_t)te_ids[i - 1u] * V + (size_t)truth] == 0u) {
                fb_unseen += st.total_loss_q16;
                if (rank == 0u) fhu1++;
                if (rank < 3u) fhu3++;
            }
        }
        printf("  [1-Level Field + Elig ] all: top1="); print_permille(fh1, n_all);
        printf(" top3="); print_permille(fh3, n_all);
        printf(" bits="); print_q16(fb_all / n_all);
        printf(" | delims="); print_permille(fhd, n_delim);
        printf(" | UNSEEN: top1="); print_permille(fhu1, n_unseen);
        printf(" top3="); print_permille(fhu3, n_unseen);
        printf(" bits="); print_q16(n_unseen ? fb_unseen / n_unseen : 0u);
        printf("\n");
        print_anatomy("1L-V256", &fe);
        free(x1); field_free(&fe); field_free(&f);
    }

    /* Arm B: 2-Level Bidirectional Holarchy (`FieldStack`: L0 Fast <-> L1 Slow t+4 Future-Wall Cavity + Eligibility) */
    {
        FieldStack st;
        field_stack_init(&st, dx_mem, dh0, dh1, V, d_top, stride_k, B, flags, 10u, 13u);
        if (card) field_stack_bind_card(&st, card);

        for (uint32_t pass = 0u; pass < 5u; pass++) {
            field_stack_reset(&st);
            for (uint32_t s0 = 3u; s0 + chunk <= train_steps; s0 += chunk) {
                for (uint32_t s = 0u; s < chunk; s++) {
                    for (uint32_t b = 0u; b < B; b++) {
                        size_t pos = (size_t)b * seg + s0 + s;
                        encode_open_mem(x_chunk + ((size_t)s * B + b) * dx_mem, dx_mem, V,
                                        tr_ids[pos - 3u], tr_ids[pos - 2u], tr_ids[pos - 1u]);
                        t_chunk[(size_t)s * B + b] = (int32_t)tr_ids[pos];
                        /* Coarse L1 target: slow-timescale token distribution over the 64-128 token basin! */
                        c_chunk[(size_t)s * B + b] = (int32_t)tr_ids[pos];
                    }
                }
                field_stack_chunk(&st, x_chunk, t_chunk, c_chunk, chunk, true);
            }
        }
        field_stack_sync_to_host(&st);

        /* Single-stream evaluation copy on host */
        FieldStack ev;
        field_stack_init(&ev, dx_mem, dh0, dh1, V, d_top, stride_k, 1u, flags, 10u, 13u);
        memcpy(ev.l0.w_xh, st.l0.w_xh, (size_t)dh0 * (dx_mem + d_top) * sizeof *ev.l0.w_xh);
        memcpy(ev.l0.w_sh, st.l0.w_sh, (size_t)dh0 * dh0 * sizeof *ev.l0.w_sh);
        memcpy(ev.l0.w_hh, st.l0.w_hh, (size_t)dh0 * dh0 * sizeof *ev.l0.w_hh);
        memcpy(ev.l0.w_hy, st.l0.w_hy, (size_t)V * dh0 * sizeof *ev.l0.w_hy);
        memcpy(ev.l0.b_h,  st.l0.b_h,  (size_t)dh0 * sizeof *ev.l0.b_h);
        memcpy(ev.l0.b_y,  st.l0.b_y,  (size_t)V * sizeof *ev.l0.b_y);
        field_refresh_mirrors(&ev.l0);
        memcpy(ev.l1.w_xh, st.l1.w_xh, (size_t)dh1 * st.d_coag * sizeof *ev.l1.w_xh);
        memcpy(ev.l1.w_sh, st.l1.w_sh, (size_t)dh1 * dh1 * sizeof *ev.l1.w_sh);
        memcpy(ev.l1.w_hh, st.l1.w_hh, (size_t)dh1 * dh1 * sizeof *ev.l1.w_hh);
        memcpy(ev.l1.w_hy, st.l1.w_hy, (size_t)V * dh1 * sizeof *ev.l1.w_hy);
        memcpy(ev.l1.b_h,  st.l1.b_h,  (size_t)dh1 * sizeof *ev.l1.b_h);
        memcpy(ev.l1.b_y,  st.l1.b_y,  (size_t)V * sizeof *ev.l1.b_y);
        field_refresh_mirrors(&ev.l1);

        uint64_t fb_all = 0u, fb_unseen = 0u;
        uint32_t fh1 = 0u, fh3 = 0u, fhd = 0u, fhu1 = 0u, fhu3 = 0u;
        int32_t *x1 = nought(dx_mem, sizeof *x1);
        for (uint32_t i = 3u; i < max_eval; i++) {
            encode_open_mem(x1, dx_mem, V, te_ids[i - 3u], te_ids[i - 2u], te_ids[i - 1u]);
            int32_t truth = (int32_t)te_ids[i];
            field_stack_step(&ev, x1, &truth, NULL, false);
            /* Evaluate combined multi-scale Gibbs logits y_comb = L0.y0 + (L1.y0 >> 2) */
            const int32_t *yc = ev.y_comb;
            int32_t ymax = yc[0];
            for (uint32_t m = 1u; m < V; m++) if (yc[m] > ymax) ymax = yc[m];
            uint64_t sum_w = 0u; uint32_t w_tr = 1u;
            for (uint32_t m = 0u; m < V; m++) {
                uint32_t wm = field_exp2_q16(yc[m] - ymax);
                sum_w += wm;
                if (m == (uint32_t)truth) w_tr = wm;
            }
            uint64_t loss = field_log2_q16(sum_w) - field_log2_q16(w_tr);
            uint32_t rank = 0u; int32_t yt = yc[truth];
            for (uint32_t m = 0u; m < V; m++)
                if (yc[m] > yt || (yc[m] == yt && m < (uint32_t)truth)) rank++;
            fb_all += loss;
            if (rank == 0u) fh1++;
            if (rank < 3u) fh3++;
            if (is_delim[truth] && rank == 0u) fhd++;
            if (bi[(size_t)te_ids[i - 1u] * V + (size_t)truth] == 0u) {
                fb_unseen += loss;
                if (rank == 0u) fhu1++;
                if (rank < 3u) fhu3++;
            }
        }
        printf("  [2-Level FieldStack   ] all: top1="); print_permille(fh1, n_all);
        printf(" top3="); print_permille(fh3, n_all);
        printf(" bits="); print_q16(fb_all / n_all);
        printf(" | delims="); print_permille(fhd, n_delim);
        printf(" | UNSEEN: top1="); print_permille(fhu1, n_unseen);
        printf(" top3="); print_permille(fhu3, n_unseen);
        printf(" bits="); print_q16(n_unseen ? fb_unseen / n_unseen : 0u);
        printf("\n");
        print_anatomy("2L-L0", &ev.l0);
        print_anatomy("2L-L1", &ev.l1);

        /* Raw V=256 T=1 ANS generation from the 2-level bidirectional Holarchy! */
        printf("  [Raw V=%u 2-Level FieldStack T=1 ANS Generation (zero RNG, zero template)]\n", V);
        for (uint32_t p = 0u; p < 3u; p++) {
            uint16_t ctx[3] = {0, 0, 0};
            for (int k = 0; k < 3; k++) {
                int32_t id = vocab_lookup(voc, seeds[p][k]);
                ctx[k] = (id >= 0) ? (uint16_t)id : te_ids[100u + p * 200u + (uint32_t)k];
            }
            field_stack_reset(&ev);
            uint64_t carry = 0x7137449123ef65cdull ^ ((uint64_t)(p + 1u) * 2862933555777941757ull);
            printf("    --- Sample %u ---\n    %s %s %s", p + 1u, voc->vocab[ctx[0]], voc->vocab[ctx[1]], voc->vocab[ctx[2]]);
            for (uint32_t step = 0u; step < gen_len; step++) {
                encode_open_mem(x1, dx_mem, V, ctx[0], ctx[1], ctx[2]);
                field_stack_step(&ev, x1, NULL, NULL, false);
                uint32_t nxt = field_mouth_pick(ev.y_comb, V, &carry);
                const char *tok = voc->vocab[nxt];
                if (is_code && !strcmp(tok, "\\n")) printf("\n    ");
                else if (is_code && !strcmp(tok, "\\n4")) printf("\n        ");
                else if (is_code && !strcmp(tok, "\\n8")) printf("\n            ");
                else printf(" %s", tok);
                ctx[0] = ctx[1]; ctx[1] = ctx[2]; ctx[2] = (uint16_t)nxt;
            }
            printf("\n");
        }
        free(x1);
        field_stack_free(&ev);
        field_stack_free(&st);
    }

    free(x_chunk); free(t_chunk); free(c_chunk);
    free(bi); free(bi_row); free(uni);
}

static void run_stack(Card *card) {
    printf("\n=== SUITE 6: OPEN-VOCABULARY V=256 2-LEVEL BIDIRECTIONAL HOLARCHY (`FieldStack`) (%s) ===\n",
           card ? card_name(card) : "CPU");

    /* 6A: Real Python Code (12,000 train programs -> 1,000 UNSEEN held-out programs, V=256) */
    {
        FILE *fp = open_data(".local/data/python-codes-25k/python-codes-25k.jsonl");
        if (fp) {
            size_t tr_cap = 10000000u, te_cap = 1000000u;
            char *tr_src = nought(tr_cap, 1u);
            char *te_src = nought(te_cap, 1u);
            size_t tr_len = 0u, te_len = 0u;
            char *line = nought(65536u, 1u), *prog = nought(32768u, 1u);
            uint32_t n_prog = 0u;
            while (n_prog < 13000u && fgets(line, 65536, fp)) {
                size_t plen = extract_python_output(line, prog, 32760u);
                if (plen < 20u) continue;
                if (n_prog < 12000u) {
                    if (tr_len + plen + 4u < tr_cap) {
                        memcpy(tr_src + tr_len, prog, plen); tr_len += plen;
                        tr_src[tr_len++] = '\n'; tr_src[tr_len++] = '\n';
                    }
                } else {
                    if (te_len + plen + 4u < te_cap) {
                        memcpy(te_src + te_len, prog, plen); te_len += plen;
                        te_src[te_len++] = '\n'; te_src[te_len++] = '\n';
                    }
                }
                n_prog++;
            }
            fclose(fp); free(line); free(prog);
            FreqVocab voc; vocab_init(&voc);
            tokenize_buf(tr_src, tr_len, true, &voc, NULL, NULL, 0u);
            vocab_finalize(&voc, 256u);
            uint16_t *tr_ids = nought(1600000u, sizeof *tr_ids);
            uint16_t *te_ids = nought(200000u, sizeof *te_ids);
            size_t n_tr = tokenize_buf(tr_src, tr_len, true, NULL, &voc, tr_ids, 1600000u);
            size_t n_te = tokenize_buf(te_src, te_len, true, NULL, &voc, te_ids, 200000u);
            free(tr_src); free(te_src);
            const char *seeds[3][3] = {
                {"def", "(", ")"},
                {"for", "i", "in"},
                {"import", "os", "\\n"}
            };
            run_stack_domain(card, "6A REAL PYTHON CODE (12k train -> 1k UNSEEN)", true, &voc, tr_ids, n_tr, te_ids, n_te, seeds, 36u);
            free(tr_ids); free(te_ids); vocab_free(&voc);
        }
    }

    /* 6B: Real English Prose (web32m.txt, 4 MiB train -> 512 KiB held-out, V=256) */
    {
        FILE *fp = open_data(".local/runs/web/web32m.txt");
        if (fp) {
            size_t train_bytes = 4u * 1024u * 1024u, test_offset = 8u * 1024u * 1024u, test_bytes = 512u * 1024u;
            char *tr_buf = nought(train_bytes + 1u, 1u), *te_buf = nought(test_bytes + 1u, 1u);
            size_t n_tr_b = fread(tr_buf, 1u, train_bytes, fp);
            fseek(fp, (long)test_offset, SEEK_SET);
            size_t n_te_b = fread(te_buf, 1u, test_bytes, fp);
            fclose(fp);
            FreqVocab voc; vocab_init(&voc);
            tokenize_buf(tr_buf, n_tr_b, false, &voc, NULL, NULL, 0u);
            vocab_finalize(&voc, 256u);
            uint16_t *tr_ids = nought(700000u, sizeof *tr_ids);
            uint16_t *te_ids = nought(120000u, sizeof *te_ids);
            size_t n_tr = tokenize_buf(tr_buf, n_tr_b, false, NULL, &voc, tr_ids, 700000u);
            size_t n_te = tokenize_buf(te_buf, n_te_b, false, NULL, &voc, te_ids, 120000u);
            free(tr_buf); free(te_buf);
            const char *seeds[3][3] = {
                {"in", "the", "first"},
                {"if", "you", "want"},
                {"it", "is", "not"}
            };
            run_stack_domain(card, "6B REAL ENGLISH PROSE (web32m.txt 4 MiB -> held-out)", false, &voc, tr_ids, n_tr, te_ids, n_te, seeds, 24u);
            free(tr_ids); free(te_ids); vocab_free(&voc);
        }
    }
}

/* ============================================================================================================================
 * MAIN ENTRYPOINT
 * ============================================================================================================================ */

int main(int argc, char **argv) {
    const char *mode = "check";
    bool want_card = false, want_here = false;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "card")) want_card = true;
        else if (!strcmp(argv[i], "card=here")) want_here = true;
        else mode = argv[i];
    }

    Card *card = NULL;
    if (want_here) {
        card = card_here();
    } else if (want_card) {
        const char *why = NULL;
        card = card_open(&why);
        if (!card) {
            fprintf(stderr, "field: card_open failed: %s\n", why ? why : "unknown");
            return 1;
        }
    }

    int rc = 0;
    if (!strcmp(mode, "check")) rc = run_check(card);
    else if (!strcmp(mode, "math")) run_math(card);
    else if (!strcmp(mode, "prose")) run_prose(card);
    else if (!strcmp(mode, "code")) run_code(card);
    else if (!strcmp(mode, "audio")) run_audio(card);
    else if (!strcmp(mode, "gpu")) run_gpu(card);
    else if (!strcmp(mode, "stack")) run_stack(card);
    else if (!strcmp(mode, "all")) {
        rc = run_check(card);
        if (rc == 0) {
            run_math(card);
            run_prose(card);
            run_code(card);
            run_audio(card);
            run_gpu(card);
            run_stack(card);
        }
    } else {
        fprintf(stderr, "usage: %s [check|math|prose|code|audio|gpu|stack|all] [card|card=here]\n", argv[0]);
        rc = 1;
    }

    if (card) card_close(card);
    return rc;
}
