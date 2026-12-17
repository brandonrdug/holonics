/* transport.c (program): self-checks, multi-membrane sensory benchmarks (arbitrary K,
 * order invariance, all 6 speakers, unsegmented streams), and L0/L1 dyadic-age recall. */
#include "transport/transport.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ---- Deterministic self-check (exact integer identities, run by make check) ---- */
static void self_check(void) {
    /* 1. Trail associativity: joining two halves equals reading all steps in sequence. */
    Trail whole = trail_new(3), left = trail_new(3), right = trail_new(3);
    Ratio steps[4][3] = {
        {{5, 0}, {0, 0}, {1, 0}},
        {{0, 0}, {5, 0}, {2, 0}},
        {{0, 3}, {2, 0}, {1, 0}},
        {{4, 0}, {0, 1}, {3, 0}},
    };
    for (size_t i = 0; i < 4; i++) trail_add(&whole, steps[i]);
    trail_add(&left, steps[0]), trail_add(&left, steps[1]);
    trail_add(&right, steps[2]), trail_add(&right, steps[3]);
    trail_join(&left, &right);
    for (size_t i = 0; i < 3; i++)
        if (whole.sum[i].up != left.sum[i].up || whole.sum[i].down != left.sum[i].down ||
            whole.area[i].up != left.area[i].up || whole.area[i].down != left.area[i].down)
            refuse("trail associativity failed");
    long long ta[3];
    for (size_t i = 0; i < 3; i++) ta[i] = (long long)left.area[i].up - (long long)left.area[i].down;
    trail_free(&whole), trail_free(&left), trail_free(&right);

    /* 2. ABBA vs BAAB collision: equal mass & whole area, separated by 2-half area cut. */
    size_t abba[32], baab[32];
    for (size_t i = 0; i < 16; i++) {
        bool a = (i < 4) || (i >= 12);
        abba[i * 2] = a ? 5 : 0, abba[i * 2 + 1] = a ? 0 : 5;
        baab[i * 2] = a ? 0 : 5, baab[i * 2 + 1] = a ? 5 : 0;
    }
    Chart c = transport_chart(16, 2);
    word *va = nought(c.width, sizeof *va), *vb = nought(c.width, sizeof *vb);
    transport_read(c, abba, va), transport_read(c, baab, vb);
    size_t off2 = 64, off3 = 64 + 3;
    Ratio dw = transport_dot_at(va + off2, vb + off2, 3, 1);
    Ratio dh = transport_dot_at(va + off3, vb + off3, 6, 1);
    Ratio dself = transport_dot_at(va + off3, va + off3, 6, 1);
    Ratio zero_s[2] = {{0, 0}, {0, 0}};
    Return ret = transport_return(zero_s, 2, 0, dself, true);
    printf("transport ref: trail_area=%lld,%lld,%lld abba_whole_dot=%lld abba_half_dot=%lld pa2_mass=%zu\n",
           ta[0], ta[1], ta[2], (long long)dw.up - (long long)dw.down, (long long)dh.up - (long long)dh.down, ret.mass);
    free(va), free(vb);
    Resolution r = resolution_new(c, 2, true, true);
    for (size_t i = 0; i < 40; i++) (void)resolution_step(&r, i & 1 ? baab : abba, i & 1, NULL, NULL);
    size_t pa = resolution_step(&r, abba, NONE, NULL, NULL);
    size_t pb = resolution_step(&r, baab, NONE, NULL, NULL);
    if (pa != 0 || pb != 1) refuse("ABBA/BAAB collision separation failed");
    resolution_free(&r);

    /* 3. Arbitrary-K MembranePool: 3 distinct synthetic regimes presented sequentially,
     * verifying dynamic spawning beyond K=2 and exact retention upon returning to regime 0. */
    Chart c3 = transport_chart(8, 4);
    MembranePool pool = pool_new(c3, 2, true, true);
    size_t pat[3][2][32];
    memset(pat, 0, sizeof pat);
    for (size_t t = 0; t < 8; t++) {
        /* Regime 0: energy in channels 0..1; label 0 rises 0->1, label 1 rises 1->0 */
        pat[0][0][t * 4 + (t < 4 ? 0 : 1)] = 7;
        pat[0][1][t * 4 + (t < 4 ? 1 : 0)] = 7;
        /* Regime 1: energy in channels 2..3; inverted class order */
        pat[1][0][t * 4 + (t < 4 ? 2 : 3)] = 7;
        pat[1][1][t * 4 + (t < 4 ? 3 : 2)] = 7;
        /* Regime 2: diagonal channels 0..3 & 1..2 */
        pat[2][0][t * 4 + (t < 4 ? 0 : 3)] = 7;
        pat[2][1][t * 4 + (t < 4 ? 3 : 0)] = 7;
    }
    for (size_t reg = 0; reg < 3; reg++)
        for (size_t i = 0; i < 80; i++) (void)pool_step(&pool, pat[reg][i & 1], i & 1, NULL, NULL);
    size_t ok3 = 0;
    for (size_t reg = 0; reg < 3; reg++)
        for (size_t cls = 0; cls < 2; cls++) ok3 += pool_step(&pool, pat[reg][cls], NONE, NULL, NULL) == cls;
    if (ok3 != 6 || pool.n_mem < 3) refuse("3-regime sequential membrane spawning failed");
    pool_seal(&pool);
    size_t ok3s = 0;
    for (size_t reg = 0; reg < 3; reg++)
        for (size_t cls = 0; cls < 2; cls++) ok3s += pool_step(&pool, pat[reg][cls], NONE, NULL, NULL) == cls;
    if (ok3 != ok3s) refuse("sealed pool disagreed with unsealed pool");
    pool_free(&pool);

    /* 4. Conserved dyadic-age recall on synthetic repeating alphabet. */
    Recall rec;
    recall_init(&rec, 8);
    for (size_t i = 0; i < 64; i++) (void)recall_step(&rec, (i * 3 + (i >> 3)) & 7);
    recall_free(&rec);
}

/* ---- Streaming sensory benchmark driver: `transport pool [damped] [averaged] [stationary] [immediate] [single]` ----
 * Wire protocol matching tools/preservation_panel.py:
 *   Line 1: T D C
 *   Following lines:
 *     LABEL x_0 ... x_{T*D-1}   (LABEL=0 read-only, LABEL=1..C teach y=LABEL-1)
 *     SIZE_MAX                  (seal pool)
 */
static int run_pool(int argc, char **argv) {
    bool damped = false, averaged = false, stationary = false, immediate = false, single = false;
    for (int i = 2; i < argc; i++) {
        if (!strcmp(argv[i], "damped")) damped = true;
        else if (!strcmp(argv[i], "averaged")) averaged = true;
        else if (!strcmp(argv[i], "stationary")) stationary = true;
        else if (!strcmp(argv[i], "immediate")) immediate = true;
        else if (!strcmp(argv[i], "single")) single = true;
    }
    size_t t = 0, d = 0, ports = 0;
    if (scanf("%zu %zu %zu", &t, &d, &ports) != 3) return 1;
    Chart c = transport_chart(t, d);
    size_t n = t * d, *x = nought(n, sizeof *x);
    if (single) {
        Resolution r = resolution_new(c, ports, damped, averaged);
        size_t label = 0;
        while (scanf("%zu", &label) == 1) {
            if (label == NONE) continue;
            for (size_t i = 0; i < n; i++)
                if (scanf("%zu", &x[i]) != 1) return 1;
            size_t said = resolution_step(&r, x, label ? label - 1 : NONE, NULL, NULL);
            printf("%zu %zu 0 0 %zu\n", said, said, resolution_choice(&r));
        }
        printf("policy 1 0 %zu %zu\n", resolution_choice(&r), r.cells);
        resolution_free(&r), free(x);
        return 0;
    }
    MembranePool p = pool_new(c, ports, damped, averaged);
    p.stationary = stationary, p.immediate = immediate;
    size_t label = 0;
    while (scanf("%zu", &label) == 1) {
        if (label == NONE) {
            pool_seal(&p);
            continue;
        }
        for (size_t i = 0; i < n; i++)
            if (scanf("%zu", &x[i]) != 1) return 1;
        PoolReading rd = {0};
        size_t said = pool_step(&p, x, label ? label - 1 : NONE, p.sealed ? NULL : &rd, NULL);
        if (p.sealed) printf("%zu\n", said);
        else printf("%zu %zu %zu %zu %zu\n", said, rd.parent, rd.child, rd.membrane, rd.stage);
    }
    printf("policy %zu %zu %zu", p.n_mem, p.changes, resolution_choice(&p.parent));
    for (size_t i = 0; i < p.n_mem; i++) printf(" %zu:%zu", resolution_choice(&p.mem[i].fit), (size_t)pool_uses_membrane(&p, i));
    putchar('\n');
    pool_free(&p), free(x);
    return 0;
}

/* ---- Dyadic-age benchmark on raw stdin bytes: `transport ages [global|open|short]` ---- */
static int run_ages(int argc, char **argv) {
    bool global = false, open = false, recent_only = false;
    for (int i = 2; i < argc; i++) {
        if (!strcmp(argv[i], "global")) global = true;
        else if (!strcmp(argv[i], "open")) open = true;
        else if (!strcmp(argv[i], "short")) recent_only = true;
    }
    unsigned char *buf = NULL;
    size_t len = 0, cap = 0;
    for (;;) {
        if (len == cap) buf = resized(buf, cap = cap ? cap << 1 : 65536, 1);
        size_t got = fread(buf + len, 1, cap - len, stdin);
        if (!got) break;
        len += got;
    }
    Recall r;
    recall_init(&r, 256);
    r.global = global, r.open = open, r.recent_only = recent_only;
    size_t half = len >> 1, W = hold_lg(r.medium.wave);
    size_t base_bits = 0, age_bits = 0, n = 0;
    for (size_t i = 0; i < len; i++) {
        (void)recall_step(&r, buf[i]);
        if (i >= half) {
            base_bits += r.baseline ? W - hold_lg(r.baseline) : W + ((size_t)1 << HOLD_FRACTION);
            age_bits += r.price ? W - hold_lg(r.price) : W + ((size_t)1 << HOLD_FRACTION);
            n++;
        }
    }
    size_t bmb = n ? (base_bits / n * 1000) >> HOLD_FRACTION : 0;
    size_t amb = n ? (age_bits / n * 1000) >> HOLD_FRACTION : 0;
    printf("ages len=%zu half=%zu simplex_mb=%zu age_mb=%zu moved=%zu farthest=%zu deepest=%zu rules=%zu cells=%zu\n",
           len, n, bmb, amb, r.moved, r.farthest, r.deepest, r.rules, r.cells);
    recall_free(&r), free(buf);
    return 0;
}

/* ---- Level-1 unit sparse AgeLaw benchmark on a text file: `transport unitage FILE N [global]` ----
 * Feeds N bytes through a 2-level Holarchy (with binder cut) and measures exact Level-1
 * second-half millibits per unit with and without sparse AgeLaw, printing learned bucket tilts. */
static int run_unitage(int argc, char **argv) {
    if (argc < 4) return 1;
    FILE *f = fopen(argv[2], "rb");
    if (!f) return 1;
    size_t n = strtoull(argv[3], NULL, 10);
    bool global = argc > 4 && !strcmp(argv[4], "global");
    unsigned char *buf = malloc(n + 1);
    n = fread(buf, 1, n, f), fclose(f);
    Holarchy h;
    holarchy_init(&h, 2);
    Registers reg;
    holarchy_registers_init(&reg, &h), reg.kinds = 256;
    holarchy_know(&h, holarchy_registers(&reg));
    AgeLaw law;
    age_law_init(&law, global);
    size_t scale[SPAN_PLACES + 1];
    size_t cuts = 0, units_half = 0, base_bits = 0, age_bits = 0;
    size_t W = hold_lg(h.lv[1].m.wave);
    size_t b_scale_sum[SPAN_PLACES + 1] = {0}, b_scale_n = 0;
    /* Clean causal evaluation: collect exact Level-1 unit stream from Holarchy, then feed strictly
     * causally into a standalone Level-1 Simplex + sparse AgeLaw so prediction strictly precedes credit. */
    size_t *ustream = NULL, un = 0, ucap = 0;
    for (size_t i = 0; i < n; i++) {
        holarchy_hear(&h, buf[i]);
        if (h.lv[0].cuts != cuts) {
            cuts = h.lv[0].cuts;
            if (un == ucap) ustream = resized(ustream, ucap = ucap ? ucap << 1 : 4096, sizeof *ustream);
            ustream[un++] = h.lv[0].cut[1];
        }
    }
    Simplex m1;
    simplex_init(&m1, NULL);
    age_law_reset(&law);
    size_t uhalf = un >> 1;
    for (size_t i = 0; i < un; i++) {
        size_t u = ustream[i];
        size_t old_p = m1.n_ports;
        size_t p = u < m1.port_of_len ? m1.port_of[u] : NONE;
        simplex_flow(&m1);
        size_t bf = (p != NONE && p < old_p) ? m1.flow[p] : 0;
        bool moved = age_law_step(&law, &m1, p, scale);
        size_t af = bf;
        if (moved && p != NONE && p < old_p) {
            age_law_apply_flow(&law, &m1, scale);
            af = m1.flow[p];
        }
        if (i >= uhalf) {
            base_bits += bf ? W - hold_lg(bf) : W + ((size_t)1 << HOLD_FRACTION);
            age_bits += af ? W - hold_lg(af) : W + ((size_t)1 << HOLD_FRACTION);
            units_half++;
            if (moved) {
                for (size_t b = 0; b <= SPAN_PLACES; b++) b_scale_sum[b] += scale[b];
                b_scale_n++;
            }
        }
        simplex_learn(&m1, u);
        age_law_touch(&law, m1.port_of[u]);
    }
    size_t bmb = units_half ? (base_bits / units_half * 1000) >> HOLD_FRACTION : 0;
    size_t amb = units_half ? (age_bits / units_half * 1000) >> HOLD_FRACTION : 0;
    printf("unitage bytes=%zu units=%zu half=%zu ports=%zu base_mb=%zu age_mb=%zu moved=%zu farthest=%zu rules=%zu\n",
           n, un, units_half, m1.n_ports, bmb, amb, law.moved, law.farthest, law.rules);
    if (b_scale_n) {
        printf("unitage mean_scale(permille, 1000=neutral):");
        for (size_t b = 0; b < 12; b++)
            printf(" b%zu=%zu", b, (b_scale_sum[b] / b_scale_n * 1000) >> HOLD_FRACTION);
        printf(" never=%zu\n", (b_scale_sum[SPAN_PLACES] / b_scale_n * 1000) >> HOLD_FRACTION);
    }
    simplex_free(&m1), age_law_free(&law), free(ustream);
    holarchy_registers_free(&reg), holarchy_free(&h), free(buf);
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 2) { self_check(); return 0; }
    if (!strcmp(argv[1], "pool")) return run_pool(argc, argv);
    if (!strcmp(argv[1], "ages")) return run_ages(argc, argv);
    if (!strcmp(argv[1], "unitage")) return run_unitage(argc, argv);
    return 1;
}
