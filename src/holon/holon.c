/* holon.c: executable Cayley wave-scattering Holon, flat CSR Holarchy, biological receptors, exact Pythagorean torsion,
 * unsupervised operator-neck / carry-borrow wave / torsion-scope logic, and 2-level speech Holarchy (holon.h).
 */
#include "holon/holon.h"

#include <stdlib.h>
#include <string.h>

enum { PAIR_A = 0, PAIR_B, PAIR_COUNT };
enum { REC_UNARY = 0, REC_OP, REC_BINARY, REC_SLOTS };
enum { SLOT_PITCH = 0, SLOT_VOICING, SLOT_RMS, SLOT_COUNT };
enum { TORSION_MIN_SCALE = CHAR_BIT + CHAR_BIT }; /* 16: elastic winding bound max_w * 16 < count */

static size_t h_sum(size_t a, size_t b, const char *what) {
    size_t z;
    HELD_ADD(&z, a, b, what);
    return z;
}

/* ==========================================================================================================================
 * 1. Cayley Wave-Scattering Holon & Exact Integer Pythagorean / Cayley Torsion
 * ========================================================================================================================== */

void holon_init(Holon *h, size_t n_sigma, size_t n_rho, size_t n_pi, size_t n_alpha) {
    memset(h, 0, sizeof *h);
    h->n_sigma = n_sigma, h->n_rho = n_rho, h->n_pi = n_pi, h->n_alpha = n_alpha;
    if (n_sigma) h->sigma = nought(n_sigma, sizeof *h->sigma);
    if (n_rho) h->rho = nought(n_rho, sizeof *h->rho);
    if (n_pi) {
        h->pi = nought(n_pi, sizeof *h->pi);
        for (size_t i = 0; i < n_pi; i++) h->pi[i].z = 1;
    }
    if (n_alpha) h->alpha = nought(n_alpha, sizeof *h->alpha);
}

void holon_free(Holon *h) {
    for (size_t i = 0; i < h->n_sigma; i++) count_free(&h->sigma[i].ring.turns);
    free(h->sigma), free(h->rho), free(h->pi), free(h->alpha);
    memset(h, 0, sizeof *h);
}

void holon_scatter_kirchhoff(HolonPort *ports, size_t n, size_t *heat) {
    if (!n) return;
    unsigned __int128 z_sum = 0, sf = 0, sb = 0;
    for (size_t i = 0; i < n; i++) {
        WavePair a = wp_cancel(ports[i].a, heat);
        ports[i].a = a;
        unsigned __int128 zi = ports[i].z ? ports[i].z : (size_t)1;
        z_sum += zi;
        sf += zi * a.fore;
        sb += zi * a.back;
    }
    if (!z_sum) return;
    unsigned __int128 uf = (sf + sf) / z_sum;
    unsigned __int128 ub = (sb + sb) / z_sum;
    WavePair u = wp_cancel((WavePair){(size_t)uf, (size_t)ub}, heat);
    for (size_t i = 0; i < n; i++) ports[i].b = wp_sub(u, ports[i].a, heat);
}

void holon_torsion_step(WavePair *q1, WavePair *q2, size_t twist_n, size_t twist_d) {
    if (!twist_d) return;
    WavePair a = wp_cancel(*q1, NULL), b = wp_cancel(*q2, NULL);
    unsigned __int128 n2 = (unsigned __int128)twist_n * twist_n;
    unsigned __int128 d2 = (unsigned __int128)twist_d * twist_d;
    unsigned __int128 den = d2 + n2;
    if (!den) return;
    /* Cos term c = (d^2 - n^2) / (d^2 + n^2) as opposing WavePair; sin term s = (2 d n) / (d^2 + n^2). */
    WavePair c_pair = d2 >= n2 ? (WavePair){(size_t)(d2 - n2), 0} : (WavePair){0, (size_t)(n2 - d2)};
    unsigned __int128 two_dn = ((unsigned __int128)twist_d * twist_n) << 1;

    /* q1' = (c * a - s * b) / den, q2' = (s * a + c * b) / den in exact unsigned __int128 WavePair arithmetic. */
    unsigned __int128 ca_f = (unsigned __int128)c_pair.fore * a.fore + (unsigned __int128)c_pair.back * a.back;
    unsigned __int128 ca_b = (unsigned __int128)c_pair.fore * a.back + (unsigned __int128)c_pair.back * a.fore;
    unsigned __int128 sb_f = two_dn * b.fore, sb_b = two_dn * b.back;
    /* Subtract s*b => add flipped (sb_b, sb_f). */
    unsigned __int128 q1_f = ca_f + sb_b, q1_b = ca_b + sb_f;
    unsigned __int128 q1_c = q1_f < q1_b ? q1_f : q1_b;
    q1_f -= q1_c, q1_b -= q1_c;

    unsigned __int128 sa_f = two_dn * a.fore, sa_b = two_dn * a.back;
    unsigned __int128 cb_f = (unsigned __int128)c_pair.fore * b.fore + (unsigned __int128)c_pair.back * b.back;
    unsigned __int128 cb_b = (unsigned __int128)c_pair.fore * b.back + (unsigned __int128)c_pair.back * b.fore;
    unsigned __int128 q2_f = sa_f + cb_f, q2_b = sa_b + cb_b;
    unsigned __int128 q2_c = q2_f < q2_b ? q2_f : q2_b;
    q2_f -= q2_c, q2_b -= q2_c;

    *q1 = (WavePair){(size_t)(q1_f / den), (size_t)(q1_b / den)};
    *q2 = (WavePair){(size_t)(q2_f / den), (size_t)(q2_b / den)};
}

/* ==========================================================================================================================
 * 2. Universal Biological Receptors (Rods & Cones / Metamers)
 * ========================================================================================================================== */

void holon_rod_init(HolonRod *r) {
    memset(r, 0, sizeof *r);
    r->fade_shift = CHAR_BIT >> 1;            /* 4: fast envelope time constant (16 packets) */
    r->slow_shift = CHAR_BIT - 1;             /* 7: slow adaptive baseline (128 packets) */
}

bool holon_rod_step(HolonRod *r, size_t mag) {
    r->prev_env = r->env;
    r->env = r->env - (r->env >> r->fade_shift) + mag;
    r->slow_env = r->slow_env - (r->slow_env >> r->slow_shift) + mag;
    /* Compare fast vs slow normalized envelope cleanly by binary place shift. */
    size_t fast_norm = r->env >> r->fade_shift;
    size_t prev_norm = r->prev_env >> r->fade_shift;
    size_t slow_norm = r->slow_env >> r->slow_shift;
    bool onset = (prev_norm <= slow_norm) && (fast_norm > slow_norm);
    if (onset) r->landmarks++;
    return onset;
}

size_t holon_cone_metamer_dist(const size_t *c1, const size_t *c2, size_t n_ch) {
    size_t s1 = 0, s2 = 0;
    for (size_t i = 0; i < n_ch; i++) s1 += c1[i], s2 += c2[i];
    if (!s1 && !s2) return 0;
    if (!s1 || !s2) return NONE;
    unsigned __int128 acc = 0;
    for (size_t i = 0; i < n_ch; i++) {
        unsigned __int128 lhs = (unsigned __int128)c1[i] * s2;
        unsigned __int128 rhs = (unsigned __int128)c2[i] * s1;
        acc += lhs >= rhs ? lhs - rhs : rhs - lhs;
    }
    unsigned __int128 den = (unsigned __int128)s1 * s2;
    size_t scale = (size_t)1 << (CHAR_BIT + (CHAR_BIT >> 1));
    return (size_t)((acc * scale) / den);
}

/* ==========================================================================================================================
 * 3. Flat Composable CSR Holarchy (CPU & RTX 4080 SUPER)
 * ========================================================================================================================== */

void holarchy_init(Holarchy *H, Card *card) {
    memset(H, 0, sizeof *H);
    H->card = card;
    H->card_dirty = true;
    if (card) card_load(card, "holon", holon_lanes);
}

static void holarchy_card_free(Holarchy *H) {
    if (!H->card) return;
    if (H->d_h_off) card_free(H->card, H->d_h_off);
    if (H->d_h_deg) card_free(H->card, H->d_h_deg);
    if (H->d_a_fore) card_free(H->card, H->d_a_fore);
    if (H->d_a_back) card_free(H->card, H->d_a_back);
    if (H->d_b_fore) card_free(H->card, H->d_b_fore);
    if (H->d_b_back) card_free(H->card, H->d_b_back);
    if (H->d_z) card_free(H->card, H->d_z);
    if (H->d_wire_pa) card_free(H->card, H->d_wire_pa);
    if (H->d_wire_pb) card_free(H->card, H->d_wire_pb);
    if (H->d_imbalance) card_free(H->card, H->d_imbalance);
    H->d_h_off = H->d_h_deg = H->d_a_fore = H->d_a_back = 0;
    H->d_b_fore = H->d_b_back = H->d_z = H->d_wire_pa = H->d_wire_pb = H->d_imbalance = 0;
    H->d_port_cap = H->d_wire_cap = H->d_holon_cap = 0;
}

void holarchy_free(Holarchy *H) {
    holarchy_card_free(H);
    free(H->h_off), free(H->h_deg);
    free(H->a_fore), free(H->a_back), free(H->b_fore), free(H->b_back), free(H->z), free(H->wired);
    free(H->wire_pa), free(H->wire_pb), free(H->imbalance_buf);
    memset(H, 0, sizeof *H);
}

size_t holarchy_add_holon(Holarchy *H, size_t n_ports, size_t z0) {
    size_t hid = H->n_holons++;
    if (H->n_holons > H->holon_cap) {
        size_t old = H->holon_cap, cap = room_past(H->n_holons);
        H->h_off = resized(H->h_off, cap, sizeof *H->h_off);
        H->h_deg = resized(H->h_deg, cap, sizeof *H->h_deg);
        memset(H->h_off + old, 0, (cap - old) * sizeof *H->h_off);
        memset(H->h_deg + old, 0, (cap - old) * sizeof *H->h_deg);
        H->holon_cap = cap;
    }
    size_t off = H->total_ports;
    H->h_off[hid] = off, H->h_deg[hid] = n_ports;
    H->total_ports = h_sum(H->total_ports, n_ports, "holarchy external ports");
    if (H->total_ports > H->port_cap) {
        size_t old = H->port_cap, cap = room_past(H->total_ports);
        H->a_fore = resized(H->a_fore, cap, sizeof *H->a_fore);
        H->a_back = resized(H->a_back, cap, sizeof *H->a_back);
        H->b_fore = resized(H->b_fore, cap, sizeof *H->b_fore);
        H->b_back = resized(H->b_back, cap, sizeof *H->b_back);
        H->z = resized(H->z, cap, sizeof *H->z);
        H->wired = resized(H->wired, cap, sizeof *H->wired);
        memset(H->a_fore + old, 0, (cap - old) * sizeof *H->a_fore);
        memset(H->a_back + old, 0, (cap - old) * sizeof *H->a_back);
        memset(H->b_fore + old, 0, (cap - old) * sizeof *H->b_fore);
        memset(H->b_back + old, 0, (cap - old) * sizeof *H->b_back);
        memset(H->z + old, 0, (cap - old) * sizeof *H->z);
        memset(H->wired + old, 0, (cap - old) * sizeof *H->wired);
        H->port_cap = cap;
    }
    for (size_t i = 0; i < n_ports; i++) H->z[off + i] = z0 ? z0 : (size_t)1;
    H->card_dirty = true;
    return hid;
}

void holarchy_wire(Holarchy *H, size_t h_a, size_t p_a, size_t h_b, size_t p_b) {
    if (h_a >= H->n_holons || h_b >= H->n_holons) refuse("holarchy wire holon index");
    if (p_a >= H->h_deg[h_a] || p_b >= H->h_deg[h_b]) refuse("holarchy wire port index");
    size_t ga = H->h_off[h_a] + p_a, gb = H->h_off[h_b] + p_b;
    size_t wi = H->n_wires++;
    if (H->n_wires > H->wire_cap) {
        size_t old = H->wire_cap, cap = room_past(H->n_wires);
        H->wire_pa = resized(H->wire_pa, cap, sizeof *H->wire_pa);
        H->wire_pb = resized(H->wire_pb, cap, sizeof *H->wire_pb);
        H->imbalance_buf = resized(H->imbalance_buf, cap, sizeof *H->imbalance_buf);
        memset(H->wire_pa + old, 0, (cap - old) * sizeof *H->wire_pa);
        memset(H->wire_pb + old, 0, (cap - old) * sizeof *H->wire_pb);
        memset(H->imbalance_buf + old, 0, (cap - old) * sizeof *H->imbalance_buf);
        H->wire_cap = cap;
    }
    H->wire_pa[wi] = ga, H->wire_pb[wi] = gb;
    H->wired[ga] = true, H->wired[gb] = true;
    H->card_dirty = true;
}

size_t holarchy_exposed_ports(const Holarchy *H) {
    size_t cnt = 0;
    for (size_t i = 0; i < H->total_ports; i++)
        if (!H->wired[i]) cnt++;
    return cnt;
}

static void holarchy_sync_card(Holarchy *H) {
    if (!H->card || !H->total_ports) return;
    if (H->n_holons > H->d_holon_cap || H->total_ports > H->d_port_cap || H->n_wires > H->d_wire_cap) {
        holarchy_card_free(H);
        H->d_holon_cap = room_past(H->n_holons ? H->n_holons : 1);
        H->d_port_cap = room_past(H->total_ports);
        H->d_wire_cap = room_past(H->n_wires ? H->n_wires : 1);
        H->d_h_off = card_alloc(H->card, H->d_holon_cap * sizeof(size_t));
        H->d_h_deg = card_alloc(H->card, H->d_holon_cap * sizeof(size_t));
        H->d_a_fore = card_alloc(H->card, H->d_port_cap * sizeof(size_t));
        H->d_a_back = card_alloc(H->card, H->d_port_cap * sizeof(size_t));
        H->d_b_fore = card_alloc(H->card, H->d_port_cap * sizeof(size_t));
        H->d_b_back = card_alloc(H->card, H->d_port_cap * sizeof(size_t));
        H->d_z = card_alloc(H->card, H->d_port_cap * sizeof(size_t));
        H->d_wire_pa = card_alloc(H->card, H->d_wire_cap * sizeof(size_t));
        H->d_wire_pb = card_alloc(H->card, H->d_wire_cap * sizeof(size_t));
        H->d_imbalance = card_alloc(H->card, H->d_wire_cap * sizeof(size_t));
        H->card_dirty = true;
    }
    if (H->card_dirty) {
        if (H->n_holons) {
            card_put(H->card, H->d_h_off, H->h_off, H->n_holons * sizeof(size_t));
            card_put(H->card, H->d_h_deg, H->h_deg, H->n_holons * sizeof(size_t));
        }
        card_put(H->card, H->d_z, H->z, H->total_ports * sizeof(size_t));
        if (H->n_wires) {
            card_put(H->card, H->d_wire_pa, H->wire_pa, H->n_wires * sizeof(size_t));
            card_put(H->card, H->d_wire_pb, H->wire_pb, H->n_wires * sizeof(size_t));
        }
        H->card_dirty = false;
    }
}

size_t holarchy_step(Holarchy *H) {
    if (!H->n_holons) return 0;
    size_t total_imb = 0;

    if (H->card) {
        holarchy_sync_card(H);
        card_put(H->card, H->d_a_fore, H->a_fore, H->total_ports * sizeof(size_t));
        card_put(H->card, H->d_a_back, H->a_back, H->total_ports * sizeof(size_t));

        HolarchyScatterOps sops = {
            .n_holons = H->n_holons,
            .h_off = H->d_h_off,
            .h_deg = H->d_h_deg,
            .a_fore = H->d_a_fore,
            .a_back = H->d_a_back,
            .b_fore = H->d_b_fore,
            .b_back = H->d_b_back,
            .z = H->d_z,
        };
        void *sargs[] = {&sops};
        card_run(H->card, "holarchy_scatter_junctions", H->n_holons, sargs);

        if (H->n_wires) {
            HolarchyExchangeOps eops = {
                .n_wires = H->n_wires,
                .wire_pa = H->d_wire_pa,
                .wire_pb = H->d_wire_pb,
                .a_fore = H->d_a_fore,
                .a_back = H->d_a_back,
                .b_fore = H->d_b_fore,
                .b_back = H->d_b_back,
                .out_imbalance = H->d_imbalance,
            };
            void *eargs[] = {&eops};
            card_run(H->card, "holarchy_exchange_ports", H->n_wires, eargs);
        }
        card_wait(H->card);
        card_get(H->card, H->a_fore, H->d_a_fore, H->total_ports * sizeof(size_t));
        card_get(H->card, H->a_back, H->d_a_back, H->total_ports * sizeof(size_t));
        card_get(H->card, H->b_fore, H->d_b_fore, H->total_ports * sizeof(size_t));
        card_get(H->card, H->b_back, H->d_b_back, H->total_ports * sizeof(size_t));
        if (H->n_wires) {
            card_get(H->card, H->imbalance_buf, H->d_imbalance, H->n_wires * sizeof(size_t));
            for (size_t w = 0; w < H->n_wires; w++) total_imb += H->imbalance_buf[w];
        }
        return total_imb;
    }

    /* Host mirror matching holon.card.c bit-for-bit. */
    for (size_t h = 0; h < H->n_holons; h++) {
        size_t off = H->h_off[h], deg = H->h_deg[h];
        if (!deg) continue;
        unsigned __int128 z_sum = 0, sf = 0, sb = 0;
        for (size_t i = 0; i < deg; i++) {
            size_t idx = off + i;
            unsigned __int128 zi = H->z[idx];
            z_sum += zi, sf += zi * H->a_fore[idx], sb += zi * H->a_back[idx];
        }
        if (!z_sum) continue;
        unsigned __int128 uf = (sf + sf) / z_sum, ub = (sb + sb) / z_sum;
        unsigned __int128 uc = uf < ub ? uf : ub;
        uf -= uc, ub -= uc;
        for (size_t i = 0; i < deg; i++) {
            size_t idx = off + i;
            unsigned __int128 rf = uf + H->a_back[idx], rb = ub + H->a_fore[idx];
            unsigned __int128 c = rf < rb ? rf : rb;
            H->b_fore[idx] = (size_t)(rf - c), H->b_back[idx] = (size_t)(rb - c);
        }
    }
    for (size_t w = 0; w < H->n_wires; w++) {
        size_t pa = H->wire_pa[w], pb = H->wire_pb[w];
        size_t baf = H->b_fore[pa], bab = H->b_back[pa];
        size_t bbf = H->b_fore[pb], bbb = H->b_back[pb];
        H->a_fore[pb] = baf, H->a_back[pb] = bab;
        H->a_fore[pa] = bbf, H->a_back[pa] = bbb;
        unsigned __int128 pa_in = (unsigned __int128)H->a_fore[pa] * H->a_fore[pa] + (unsigned __int128)H->a_back[pa] * H->a_back[pa];
        unsigned __int128 pb_in = (unsigned __int128)H->a_fore[pb] * H->a_fore[pb] + (unsigned __int128)H->a_back[pb] * H->a_back[pb];
        unsigned __int128 pa_out = (unsigned __int128)baf * baf + (unsigned __int128)bab * bab;
        unsigned __int128 pb_out = (unsigned __int128)bbf * bbf + (unsigned __int128)bbb * bbb;
        unsigned __int128 lhs = pa_in + pb_in, rhs = pa_out + pb_out;
        total_imb += (size_t)(lhs >= rhs ? lhs - rhs : rhs - lhs);
    }
    return total_imb;
}

/* ==========================================================================================================================
 * 4. Unsupervised Operator-Neck, Carry-Borrow Wave & Torsion-Scope Logic Holon
 * ========================================================================================================================== */

void holon_logic_init(HolonLogic *L) { memset(L, 0, sizeof *L); }

void holon_logic_free(HolonLogic *L) {
    free(L->syms), free(L->sym_cnt), free(L->is_neck);
    free(L->bg_src), free(L->bg_dst), free(L->bg_cnt);
    free(L->torsion), free(L->unary);
    for (size_t i = 0; i < L->n_ops; i++) free(L->ops[i].neutral_votes), free(L->ops[i].head_votes);
    free(L->ops), free(L->base_rules), free(L->carry_rules), free(L->emit_rules);
    memset(L, 0, sizeof *L);
}

static size_t logic_find_sym(const HolonLogic *L, size_t sym) {
    for (size_t i = 0; i < L->n_syms; i++)
        if (L->syms[i] == sym) return i;
    return NONE;
}

static size_t logic_ensure_sym(HolonLogic *L, size_t sym) {
    size_t idx = logic_find_sym(L, sym);
    if (idx != NONE) return idx;
    idx = L->n_syms++;
    if (L->n_syms > L->sym_cap) {
        size_t old = L->sym_cap, cap = room_past(L->n_syms);
        L->syms = resized(L->syms, cap, sizeof *L->syms);
        L->sym_cnt = resized(L->sym_cnt, cap, sizeof *L->sym_cnt);
        L->is_neck = resized(L->is_neck, cap, sizeof *L->is_neck);
        memset(L->syms + old, 0, (cap - old) * sizeof *L->syms);
        memset(L->sym_cnt + old, 0, (cap - old) * sizeof *L->sym_cnt);
        memset(L->is_neck + old, 0, (cap - old) * sizeof *L->is_neck);
        L->sym_cap = cap;
    }
    L->syms[idx] = sym;
    return idx;
}

static void logic_add_bg(HolonLogic *L, size_t si, size_t di) {
    for (size_t i = 0; i < L->n_bg; i++) {
        if (L->bg_src[i] == si && L->bg_dst[i] == di) {
            L->bg_cnt[i]++;
            return;
        }
    }
    size_t idx = L->n_bg++;
    if (L->n_bg > L->bg_cap) {
        size_t cap = room_past(L->n_bg);
        L->bg_src = resized(L->bg_src, cap, sizeof *L->bg_src);
        L->bg_dst = resized(L->bg_dst, cap, sizeof *L->bg_dst);
        L->bg_cnt = resized(L->bg_cnt, cap, sizeof *L->bg_cnt);
        L->bg_cap = cap;
    }
    L->bg_src[idx] = si, L->bg_dst[idx] = di, L->bg_cnt[idx] = 1;
}

static size_t logic_bg_get(const HolonLogic *L, size_t si, size_t di) {
    for (size_t i = 0; i < L->n_bg; i++)
        if (L->bg_src[i] == si && L->bg_dst[i] == di) return L->bg_cnt[i];
    return 0;
}

static bool logic_sym_is_neck(const HolonLogic *L, size_t sym) {
    size_t idx = logic_find_sym(L, sym);
    return idx != NONE && L->is_neck[idx];
}

static void eval_torsion_pair(const size_t *stream, size_t n, size_t o, size_t c,
                              size_t *out_max_w, size_t *out_zh, size_t *out_neg) {
    size_t w = 0, neg = 0, max_w = 0, zh = 0;
    for (size_t i = 0; i < n; i++) {
        if (stream[i] == o) {
            w++;
            if (w > max_w) max_w = w;
        } else if (stream[i] == c) {
            if (w) {
                w--;
                if (!w) zh++;
            } else {
                neg++;
            }
        }
    }
    *out_max_w = max_w, *out_zh = zh, *out_neg = neg;
}

void holon_logic_discover(HolonLogic *L, const size_t *stream, size_t n) {
    if (!n) return;
    size_t prev_idx = NONE;
    for (size_t i = 0; i < n; i++) {
        size_t idx = logic_ensure_sym(L, stream[i]);
        L->sym_cnt[idx]++;
        if (prev_idx != NONE) logic_add_bg(L, prev_idx, idx);
        prev_idx = idx;
    }

    /* 1. Unsupervised Neck discovery: zero self-repeat + (structural frequency or strong left/right asymmetry). */
    for (size_t si = 0; si < L->n_syms; si++) {
        size_t cnt = L->sym_cnt[si];
        if (cnt < PAIR_COUNT) continue;
        size_t self_c = logic_bg_get(L, si, si);
        size_t bidir = 0, uni = 0;
        for (size_t x = 0; x < L->n_syms; x++) {
            bool has_in = logic_bg_get(L, x, si) > 0;
            bool has_out = logic_bg_get(L, si, x) > 0;
            if (has_in || has_out) uni++;
            if (has_in && has_out) bidir++;
        }
        bool asym = uni && ((uni - bidir) * (CHAR_BIT >> 1) >= uni * (PAIR_COUNT + 1)); /* >= 3/4 asymmetric */
        bool struct_freq = (cnt * L->n_syms * PAIR_COUNT) >= n;                         /* >= 1/2 of uniform mean */
        if (!self_c && (struct_freq || asym)) L->is_neck[si] = true;
    }

    /* 2. Unsupervised Torsion Pair discovery: zero-negative, elastically bounded winding (max_w * 16 < count),
     *    matching counts (within 1/16), and strictly higher return-to-zero count than its reverse. */
    L->n_torsion = 0;
    size_t min_cnt = WORD_PLACES;
    for (size_t oi = 0; oi < L->n_syms; oi++) {
        size_t co = L->sym_cnt[oi];
        if (co < min_cnt) continue;
        for (size_t ci = 0; ci < L->n_syms; ci++) {
            if (oi == ci) continue;
            size_t cc = L->sym_cnt[ci];
            if (cc < min_cnt) continue;
            size_t hi = co > cc ? co : cc, lo = co < cc ? co : cc;
            if ((hi - lo) * TORSION_MIN_SCALE > hi) continue;
            size_t mw = 0, zh = 0, neg = 0;
            eval_torsion_pair(stream, n, L->syms[oi], L->syms[ci], &mw, &zh, &neg);
            if (neg || !mw || mw * TORSION_MIN_SCALE >= co) continue;
            size_t rmw = 0, rzh = 0, rneg = 0;
            eval_torsion_pair(stream, n, L->syms[ci], L->syms[oi], &rmw, &rzh, &rneg);
            if (zh <= rzh) continue;
            size_t ti = L->n_torsion++;
            if (L->n_torsion > L->torsion_cap) {
                size_t cap = room_past(L->n_torsion);
                L->torsion = resized(L->torsion, cap, sizeof *L->torsion);
                L->torsion_cap = cap;
            }
            L->torsion[ti] = (HolonTorsionPair){
                .open_sym = L->syms[oi], .close_sym = L->syms[ci], .max_depth = mw, .count = co, .zero_hits = zh};
        }
    }
}

static void sym_vote_add(HolonSymVote **arr, size_t *len, size_t *cap, size_t sym) {
    for (size_t i = 0; i < *len; i++) {
        if ((*arr)[i].sym == sym) {
            (*arr)[i].count++;
            return;
        }
    }
    if (*len == *cap) {
        size_t ncap = room_past(*len + 1);
        *arr = resized(*arr, ncap, sizeof **arr);
        *cap = ncap;
    }
    (*arr)[(*len)++] = (HolonSymVote){.sym = sym, .count = 1};
}

static size_t sym_vote_mode(const HolonSymVote *arr, size_t len) {
    size_t best_s = NONE, best_c = 0;
    for (size_t i = 0; i < len; i++)
        if (arr[i].count > best_c) best_c = arr[i].count, best_s = arr[i].sym;
    return best_s;
}

static HolonUnaryAntenna *logic_ensure_unary(HolonLogic *L, size_t fold) {
    for (size_t i = 0; i < L->n_unary; i++)
        if (L->unary[i].fold_sym == fold) return &L->unary[i];
    size_t idx = L->n_unary++;
    if (L->n_unary > L->unary_cap) {
        size_t old = L->unary_cap, cap = room_past(L->n_unary);
        L->unary = resized(L->unary, cap, sizeof *L->unary);
        memset(L->unary + old, 0, (cap - old) * sizeof *L->unary);
        L->unary_cap = cap;
    }
    L->unary[idx].fold_sym = fold;
    return &L->unary[idx];
}

static HolonOpMeta *logic_ensure_op(HolonLogic *L, size_t op) {
    for (size_t i = 0; i < L->n_ops; i++)
        if (L->ops[i].op_sym == op) return &L->ops[i];
    size_t idx = L->n_ops++;
    if (L->n_ops > L->op_cap) {
        size_t old = L->op_cap, cap = room_past(L->n_ops);
        L->ops = resized(L->ops, cap, sizeof *L->ops);
        memset(L->ops + old, 0, (cap - old) * sizeof *L->ops);
        L->op_cap = cap;
    }
    L->ops[idx].op_sym = op, L->ops[idx].neutral_sym = NONE, L->ops[idx].carry_head_sym = NONE;
    return &L->ops[idx];
}

static const HolonOpMeta *logic_find_op(const HolonLogic *L, size_t op) {
    for (size_t i = 0; i < L->n_ops; i++)
        if (L->ops[i].op_sym == op) return &L->ops[i];
    return NULL;
}

static void rule_record_out(HolonJunctionRule **arr, size_t *len, size_t *cap, size_t op, size_t a, size_t b, size_t out_s) {
    for (size_t i = 0; i < *len; i++) {
        if ((*arr)[i].op == op && (*arr)[i].a == a && (*arr)[i].b == b && (*arr)[i].out_sym == out_s) {
            (*arr)[i].out_cnt++;
            return;
        }
    }
    if (*len == *cap) {
        size_t ncap = room_past(*len + 1);
        *arr = resized(*arr, ncap, sizeof **arr);
        *cap = ncap;
    }
    (*arr)[(*len)++] = (HolonJunctionRule){.op = op, .a = a, .b = b, .cin = 0, .out_sym = out_s, .out_cnt = 1, .emit0 = 0, .emit1 = 0};
}

static size_t rule_query_out(const HolonJunctionRule *arr, size_t len, size_t op, size_t a, size_t b) {
    size_t best_s = NONE, best_c = 0;
    for (size_t i = 0; i < len; i++) {
        if (arr[i].op == op && arr[i].a == a && arr[i].b == b && arr[i].out_cnt > best_c) {
            best_c = arr[i].out_cnt, best_s = arr[i].out_sym;
        }
    }
    return best_s;
}

static void rule_record_emit(HolonLogic *L, size_t op, size_t a, size_t b, size_t cin, size_t emitted) {
    for (size_t i = 0; i < L->n_emit; i++) {
        if (L->emit_rules[i].op == op && L->emit_rules[i].a == a && L->emit_rules[i].b == b && L->emit_rules[i].cin == cin) {
            if (emitted) L->emit_rules[i].emit1++;
            else L->emit_rules[i].emit0++;
            return;
        }
    }
    if (L->n_emit == L->emit_cap) {
        size_t cap = room_past(L->n_emit + 1);
        L->emit_rules = resized(L->emit_rules, cap, sizeof *L->emit_rules);
        L->emit_cap = cap;
    }
    L->emit_rules[L->n_emit++] = (HolonJunctionRule){
        .op = op, .a = a, .b = b, .cin = cin, .out_sym = 0, .out_cnt = 0, .emit0 = emitted ? 0 : 1, .emit1 = emitted ? 1 : 0};
}

static size_t rule_query_emit(const HolonLogic *L, size_t op, size_t a, size_t b, size_t cin) {
    for (size_t i = 0; i < L->n_emit; i++) {
        if (L->emit_rules[i].op == op && L->emit_rules[i].a == a && L->emit_rules[i].b == b && L->emit_rules[i].cin == cin) {
            return L->emit_rules[i].emit1 > L->emit_rules[i].emit0 ? 1 : 0;
        }
    }
    return 0;
}

typedef struct {
    size_t off[REC_SLOTS], len[REC_SLOTS], neck[REC_SLOTS];
    size_t n_spans;
} ParsedRec;

static ParsedRec parse_one_record(const HolonLogic *L, const size_t *stream, size_t start, size_t end) {
    ParsedRec pr;
    memset(&pr, 0, sizeof pr);
    size_t span_start = NONE;
    for (size_t i = start; i <= end; i++) {
        bool at_end = (i == end);
        bool neck = at_end || logic_sym_is_neck(L, stream[i]);
        if (!neck) {
            if (span_start == NONE) span_start = i;
        } else if (span_start != NONE) {
            if (pr.n_spans < REC_SLOTS) {
                pr.off[pr.n_spans] = span_start;
                pr.len[pr.n_spans] = i - span_start;
                pr.neck[pr.n_spans] = at_end ? NONE : stream[i];
                pr.n_spans++;
            }
            span_start = NONE;
        } else if (!at_end && pr.n_spans > 0) {
            /* Consecutive necks (e.g. spaces around operator): retain rarer structural operator. */
            size_t prev_n = pr.neck[pr.n_spans - 1];
            size_t ci = logic_find_sym(L, stream[i]), pi = logic_find_sym(L, prev_n);
            if (ci != NONE && pi != NONE && L->sym_cnt[ci] < L->sym_cnt[pi]) pr.neck[pr.n_spans - 1] = stream[i];
        }
    }
    return pr;
}

void holon_logic_learn(HolonLogic *L, const size_t *stream, size_t n, size_t rec_sep) {
    if (!n) return;
    if (!L->n_syms) holon_logic_discover(L, stream, n);

    /* Pass 1: unary forward/dihedral antennae + binary r=0 base collision map + neutral identity discovery. */
    size_t start = 0;
    for (size_t i = 0; i <= n; i++) {
        if (i < n && stream[i] != rec_sep) continue;
        if (i > start) {
            ParsedRec pr = parse_one_record(L, stream, start, i);
            if (pr.n_spans == PAIR_COUNT && pr.len[0] && pr.len[1] && pr.len[0] == pr.len[1]) {
                HolonUnaryAntenna *ua = logic_ensure_unary(L, pr.neck[0]);
                size_t len = pr.len[0];
                for (size_t j = 0; j < len; j++) {
                    ua->fwd_tot++, ua->rev_tot++;
                    if (stream[pr.off[0] + j] == stream[pr.off[1] + j]) ua->fwd_hit++;
                    if (stream[pr.off[0] + len - 1 - j] == stream[pr.off[1] + j]) ua->rev_hit++;
                }
            } else if (pr.n_spans == REC_SLOTS && pr.len[0] && pr.len[1] && pr.len[REC_BINARY]) {
                size_t op = pr.neck[0];
                size_t a0 = stream[pr.off[0] + pr.len[0] - 1];
                size_t b0 = stream[pr.off[1] + pr.len[1] - 1];
                size_t c0 = stream[pr.off[REC_BINARY] + pr.len[REC_BINARY] - 1];
                rule_record_out(&L->base_rules, &L->n_base, &L->base_cap, op, a0, b0, c0);
                HolonOpMeta *om = logic_ensure_op(L, op);
                if (a0 == c0) sym_vote_add(&om->neutral_votes, &om->nv_len, &om->nv_cap, b0);
                if (b0 == c0) sym_vote_add(&om->neutral_votes, &om->nv_len, &om->nv_cap, a0);
            }
        }
        start = i + 1;
    }
    for (size_t i = 0; i < L->n_ops; i++) L->ops[i].neutral_sym = sym_vote_mode(L->ops[i].neutral_votes, L->ops[i].nv_len);

    /* Pass 2: backward time-reversal carry/borrow particle attribution across r = 1, 2, ... */
    start = 0;
    for (size_t i = 0; i <= n; i++) {
        if (i < n && stream[i] != rec_sep) continue;
        if (i > start) {
            ParsedRec pr = parse_one_record(L, stream, start, i);
            if (pr.n_spans == REC_SLOTS && pr.len[0] && pr.len[1] && pr.len[REC_BINARY]) {
                size_t op = pr.neck[0];
                HolonOpMeta *om = logic_ensure_op(L, op);
                size_t z = om->neutral_sym;
                if (z != NONE) {
                    size_t la = pr.len[0], lb = pr.len[1], lc = pr.len[REC_BINARY];
                    size_t max_l = la > lb ? la : lb;
                    if (lc > max_l) max_l = lc;
                    size_t prev_a = 0, prev_b = 0, prev_cin = 0;
                    for (size_t r = 0; r < max_l; r++) {
                        size_t ar = r < la ? stream[pr.off[0] + la - 1 - r] : z;
                        size_t br = r < lb ? stream[pr.off[1] + lb - 1 - r] : z;
                        size_t cr = r < lc ? stream[pr.off[REC_BINARY] + lc - 1 - r] : z;
                        size_t base_c = rule_query_out(L->base_rules, L->n_base, op, ar, br);
                        size_t cin = 0;
                        if (r > 0) {
                            if (base_c != NONE && cr == base_c) cin = 0;
                            else {
                                cin = 1;
                                rule_record_out(&L->carry_rules, &L->n_carry, &L->carry_cap, op, ar, br, cr);
                                if (ar == z && br == z) sym_vote_add(&om->head_votes, &om->hv_len, &om->hv_cap, cr);
                            }
                            rule_record_emit(L, op, prev_a, prev_b, prev_cin, cin);
                        }
                        prev_a = ar, prev_b = br, prev_cin = cin;
                    }
                }
            }
        }
        start = i + 1;
    }
    for (size_t i = 0; i < L->n_ops; i++) L->ops[i].carry_head_sym = sym_vote_mode(L->ops[i].head_votes, L->ops[i].hv_len);
}

size_t holon_logic_infer_unary(const HolonLogic *L, const size_t *a, size_t na, size_t fold, size_t *out, size_t out_cap) {
    bool reflect = false;
    for (size_t i = 0; i < L->n_unary; i++) {
        if (L->unary[i].fold_sym == fold) {
            size_t ft = L->unary[i].fwd_tot ? L->unary[i].fwd_tot : 1;
            size_t rt = L->unary[i].rev_tot ? L->unary[i].rev_tot : 1;
            reflect = ((unsigned __int128)L->unary[i].rev_hit * ft) > ((unsigned __int128)L->unary[i].fwd_hit * rt);
            break;
        }
    }
    size_t n_out = na < out_cap ? na : out_cap;
    for (size_t j = 0; j < n_out; j++) out[j] = reflect ? a[na - 1 - j] : a[j];
    return n_out;
}

size_t holon_logic_infer_binary(const HolonLogic *L, const size_t *a, size_t na, size_t op,
                                const size_t *b, size_t nb, size_t *out, size_t out_cap) {
    const HolonOpMeta *om = logic_find_op(L, op);
    if (!om || om->neutral_sym == NONE) return 0;
    size_t z = om->neutral_sym;
    size_t max_l = na > nb ? na : nb;
    size_t *rev = nought(max_l + 1, sizeof *rev);
    size_t rlen = 0, cin = 0;

    /* Right-to-left bidirectional carry/borrow wave sweep settling all carries before left-to-right emission. */
    for (size_t r = 0; r < max_l; r++) {
        size_t ar = r < na ? a[na - 1 - r] : z;
        size_t br = r < nb ? b[nb - 1 - r] : z;
        size_t cr = cin ? rule_query_out(L->carry_rules, L->n_carry, op, ar, br)
                        : rule_query_out(L->base_rules, L->n_base, op, ar, br);
        if (cr == NONE) cr = z;
        rev[rlen++] = cr;
        cin = rule_query_emit(L, op, ar, br, cin);
    }
    if (cin && om->carry_head_sym != NONE && om->carry_head_sym != z) rev[rlen++] = om->carry_head_sym;
    while (rlen > 1 && rev[rlen - 1] == z) rlen--;

    size_t n_out = rlen < out_cap ? rlen : out_cap;
    for (size_t j = 0; j < n_out; j++) out[j] = rev[rlen - 1 - j];
    free(rev);
    return n_out;
}

/* ==========================================================================================================================
 * 5. Two-Level Speech/Sequence Holarchy (Holon 0: Vocal Tract <-> Holon 1: Rod-Landmark Syllable Holon)
 * ========================================================================================================================== */

void holon_speech2_init(HolonSpeech2 *S, Card *card) {
    memset(S, 0, sizeof *S);
    wave_init(&S->fast, card);
    wave_port_init(&S->slow, S->fast.unit);
    holon_rod_init(&S->rod);
}

void holon_speech2_free(HolonSpeech2 *S) {
    wave_free(&S->fast);
    wave_port_free(&S->slow);
    free(S->mode_seq), free(S->seed_modes);
    memset(S, 0, sizeof *S);
}

void holon_speech2_ingest(HolonSpeech2 *S, const size_t *x, size_t n) {
    if (!n) return;
    /* Holon 0 ingests raw waveform via passive Kelly-Lochbaum + vocal-tract WaveCavity. */
    wave_ingest(&S->fast, x, n);
    if (S->fast.manifold.kind != WAVE_MANIFOLD_CONTINUOUS || !S->fast.cavity.n_modes) return;

    /* Replay packet signatures through Holon 0's settled cavity to collect exact mode sequence for Holon 1
     * AND trigger Rod landmarks on syllable onsets! */
    size_t ord = S->fast.kl_order, plen = S->fast.packet_len, dim = S->fast.cavity.dim;
    size_t n_pack = n / plen;
    if (!n_pack) return;
    S->mode_seq = room_for(S->mode_seq, &S->seq_cap, n_pack, sizeof *S->mode_seq);
    S->seq_len = 0;

    size_t lip_den = (size_t)1 << (CHAR_BIT >> 1);
    size_t lip_num = lip_den - 1;
    WavePair prev_u = wp_zero();
    WavePair *seg = nought(plen, sizeof *seg);
    WavePair *kvec = nought(ord, sizeof *kvec);
    WavePair *kl_b = nought(ord, sizeof *kl_b);
    WavePair *sig = nought(dim, sizeof *sig);
    size_t *heats = nought(S->fast.cavity.n_modes, sizeof *heats);
    size_t *wt = nought(dim, sizeof *wt);
    for (size_t j = 0; j < ord; j++) wt[j] = j < (CHAR_BIT >> 1) ? (PAIR_COUNT + 1) : 1;
    wt[ord + SLOT_PITCH] = CHAR_BIT, wt[ord + SLOT_VOICING] = 1, wt[ord + SLOT_RMS] = CHAR_BIT >> 1;

    /* Walk stream through Holon 0 -> Rod receptor -> Holon 1 (deep 12-step coincidence + time-reversal cavity!). */
    size_t best_onset_idx = 0, best_onset_rms = 0;
    for (size_t pi = 0; pi < n_pack; pi++) {
        const size_t *blk = x + pi * plen;
        for (size_t s = 0; s < plen; s++) {
            WavePair u = wp_cancel((WavePair){blk[s], S->fast.manifold.mid}, NULL);
            seg[s] = wp_sub(u, wp_scale_div(prev_u, lip_num, lip_den), NULL);
            prev_u = u;
        }
        wave_schur_parcor(seg, plen, ord, S->fast.unit, kvec);
        unsigned __int128 e_sum = 0;
        for (size_t s = 0; s < plen; s++) {
            WavePair r = wave_kl_analyze_one(seg[s], kvec, ord, S->fast.unit, kl_b);
            unsigned __int128 mag = wp_mag(r);
            e_sum += mag * mag;
        }
        size_t rms = wave_isqrt(e_sum / plen);
        for (size_t j = 0; j < ord; j++) sig[j] = kvec[j];
        sig[ord + SLOT_PITCH] = wp_fore(WORD_PLACES << 1);
        sig[ord + SLOT_VOICING] = wp_fore(S->fast.unit >> 1);
        sig[ord + SLOT_RMS] = wp_fore(rms);

        /* Match mode on spectral/energy components (pitch slot weight 0 here so fast scan runs on card cleanly!). */
        wt[ord + SLOT_PITCH] = 0, wt[ord + SLOT_VOICING] = 0;
        wave_cavity_scan(&S->fast.cavity, sig, wt, heats);
        size_t bk = 0, bh = NONE;
        for (size_t k = 0; k < S->fast.cavity.n_modes; k++)
            if (heats[k] < bh) bh = heats[k], bk = k;

        bool landmark = holon_rod_step(&S->rod, rms);
        if (landmark && rms > best_onset_rms && pi > CHAR_BIT) {
            best_onset_rms = rms, best_onset_idx = pi;
        }
        S->mode_seq[S->seq_len++] = bk;
        (void)wave_port_step(&S->slow, bk, true);
    }

    /* Save an 8-packet voiced syllable onset seed to prime Holon 1 during open-loop writing. */
    S->seed_len = CHAR_BIT;
    if (S->seed_len > S->seq_len) S->seed_len = S->seq_len;
    S->seed_modes = resized(S->seed_modes, S->seed_len ? S->seed_len : 1, sizeof *S->seed_modes);
    size_t s0 = best_onset_idx >= S->seed_len ? best_onset_idx - S->seed_len : 0;
    for (size_t i = 0; i < S->seed_len; i++) S->seed_modes[i] = S->mode_seq[s0 + i];

    free(wt), free(heats), free(sig), free(kl_b), free(kvec), free(seg);
}

void holon_speech2_generate(HolonSpeech2 *S, size_t *out, size_t n_out) {
    if (!n_out || !S->fast.cavity.n_modes) return;
    /* Prime Holon 1's deep coincidence wave with a real voiced syllable onset (no learning). */
    wave_port_reset(&S->slow);
    size_t cur_mode = 0;
    for (size_t i = 0; i < S->seed_len; i++) {
        cur_mode = S->seed_modes[i];
        (void)wave_port_step(&S->slow, cur_mode, false);
    }

    size_t dim = S->fast.cavity.dim, ord = S->fast.kl_order, plen = S->fast.packet_len;
    WavePair *prev_p = nought(dim, sizeof *prev_p);
    WavePair *cur_p = nought(dim, sizeof *cur_p);
    WavePair *km = nought(ord, sizeof *km);
    WavePair *syn_b = nought(ord, sizeof *syn_b);
    wave_cavity_profile(&S->fast.cavity, cur_mode, prev_p);

    WaveCoprimeBank turb;
    wave_coprime_init(&turb, CHAR_BIT - 1, SPAN_PLACES + WORD_PLACES);
    size_t phase = 0;
    WavePair deemph = wp_zero();
    size_t lip_den = (size_t)1 << (CHAR_BIT >> 1), lip_num = lip_den - 1;
    size_t min_pitch = WORD_PLACES + (CHAR_BIT >> 1);
    size_t written = 0;

    /* Holon 1 autonomously emits long-horizon multi-syllable mode trajectories; Holon 0 slews vocal tract smoothly! */
    while (written < n_out) {
        size_t nxt_mode = wave_port_step(&S->slow, NONE, false);
        if (nxt_mode >= S->fast.cavity.n_modes) nxt_mode = cur_mode;
        wave_cavity_profile(&S->fast.cavity, nxt_mode, cur_p);
        cur_mode = nxt_mode;

        for (size_t s = 0; s < plen && written < n_out; s++) {
            size_t a = plen - s, b = s;
            for (size_t j = 0; j < ord; j++) {
                km[j] = wp_add(wp_scale_div(prev_p[j], a, plen), wp_scale_div(cur_p[j], b, plen), NULL);
            }
            size_t p0 = (prev_p[ord + SLOT_PITCH].fore * a + cur_p[ord + SLOT_PITCH].fore * b) / plen;
            size_t v0 = (prev_p[ord + SLOT_VOICING].fore * a + cur_p[ord + SLOT_VOICING].fore * b) / plen;
            size_t rms = (prev_p[ord + SLOT_RMS].fore * a + cur_p[ord + SLOT_RMS].fore * b) / plen;
            if (p0 < min_pitch) p0 = min_pitch;

            phase++;
            if (phase >= p0) phase -= p0;
            WavePair gv = wave_glottal_pulse(phase, p0, S->fast.unit);
            WavePair nv = wave_coprime_step(&turb, S->fast.unit);
            size_t unv = S->fast.unit > v0 ? S->fast.unit - v0 : 0;
            WavePair exc = wp_add(wp_scale_div(gv, v0, S->fast.unit), wp_scale_div(nv, unv, S->fast.unit), NULL);
            exc = wp_scale_div(exc, rms, S->fast.unit >> 1);

            WavePair y = wave_kl_synth_one(exc, km, ord, S->fast.unit, syn_b);
            deemph = wp_add(y, wp_scale_div(deemph, lip_num, lip_den), NULL);

            size_t span_hi = S->fast.manifold.v_hi - S->fast.manifold.mid;
            size_t span_lo = S->fast.manifold.mid - S->fast.manifold.v_lo;
            size_t val = S->fast.manifold.mid;
            if (deemph.fore >= deemph.back) {
                size_t mag = deemph.fore - deemph.back;
                if (mag > span_hi) mag = span_hi, deemph = wp_fore(mag);
                val = S->fast.manifold.mid + mag;
            } else {
                size_t mag = deemph.back - deemph.fore;
                if (mag > span_lo) mag = span_lo, deemph = wp_back(mag);
                val = S->fast.manifold.mid - mag;
            }
            out[written++] = val;
        }
        memcpy(prev_p, cur_p, dim * sizeof *prev_p);
    }

    wave_coprime_free(&turb);
    free(prev_p), free(cur_p), free(km), free(syn_b);
}
