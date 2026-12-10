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
            if (neg * (SPAN_PLACES << PAIR_COUNT) >= co || !mw || mw * TORSION_MIN_SCALE >= co || zh <= mw * PAIR_COUNT) continue;
            size_t rmw = 0, rzh = 0, rneg = 0;
            eval_torsion_pair(stream, n, L->syms[ci], L->syms[oi], &rmw, &rzh, &rneg);
            if (neg > rneg || (zh <= rzh && !(neg < rneg && mw > rmw))) continue;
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
 * 5. Live Scoped Wormhole Binding & Torsion-Pair Boundary Gate (HolonScope)
 * ========================================================================================================================== */

static size_t scope_find_port(const WavePortCavity *pc, size_t sym) {
    for (size_t i = 0; i < pc->n_ports; i++)
        if (pc->port_sym[i] == sym) return i;
    return NONE;
}

static bool scope_is_torsion(const HolonLogic *L, size_t sym) {
    for (size_t t = 0; t < L->n_torsion; t++)
        if (L->torsion[t].open_sym == sym || L->torsion[t].close_sym == sym) return true;
    return false;
}

static void scope_tok_push(size_t **buf, size_t *len, size_t *cap, size_t sym) {
    if (*len == *cap) {
        size_t ncap = room_past(*len + 1);
        *buf = resized(*buf, ncap, sizeof **buf);
        *cap = ncap;
    }
    (*buf)[(*len)++] = sym;
}

static void scope_bind(HolonScope *sc, const size_t *tok, size_t len, size_t indent) {
    if (!len) return;
    for (size_t i = 0; i < sc->n_entries; i++) {
        if (sc->entries[i].len == len && memcmp(sc->entries[i].syms, tok, len * sizeof *tok) == 0) {
            if (indent < sc->entries[i].indent) sc->entries[i].indent = indent;
            sc->entries[i].step_born = sc->step_count;
            return;
        }
    }
    size_t idx = sc->n_entries++;
    if (sc->n_entries > sc->entry_cap) {
        size_t old = sc->entry_cap, cap = room_past(sc->n_entries);
        sc->entries = resized(sc->entries, cap, sizeof *sc->entries);
        memset(sc->entries + old, 0, (cap - old) * sizeof *sc->entries);
        sc->entry_cap = cap;
    }
    sc->entries[idx].syms = nought(len, sizeof *tok);
    memcpy(sc->entries[idx].syms, tok, len * sizeof *tok);
    sc->entries[idx].len = len, sc->entries[idx].cap = len;
    sc->entries[idx].indent = indent, sc->entries[idx].step_born = sc->step_count;
}

static void scope_unwind(HolonScope *sc, size_t cur_indent) {
    size_t w = 0;
    for (size_t i = 0; i < sc->n_entries; i++) {
        if (sc->entries[i].indent <= cur_indent) {
            if (w != i) sc->entries[w] = sc->entries[i];
            w++;
        } else {
            free(sc->entries[i].syms);
        }
    }
    sc->n_entries = w;
}

void holon_scope_init(HolonScope *sc, const HolonLogic *L, size_t rec_sym) {
    memset(sc, 0, sizeof *sc);
    sc->logic = L;
    sc->rec_sym = rec_sym;
    sc->sep_sym = NONE;
    /* Auto-discover dominant whitespace/separator symbol (highest count != rec_sym, zero hardcoded ASCII!). */
    size_t best_c = 0;
    for (size_t i = 0; i < L->n_syms; i++) {
        if (L->syms[i] != rec_sym && L->sym_cnt[i] > best_c) best_c = L->sym_cnt[i], sc->sep_sym = L->syms[i];
    }
    if (L->n_syms) {
        sc->is_delim = nought(L->n_syms, sizeof *sc->is_delim);
        size_t sep_i = sc->sep_sym != NONE ? logic_find_sym(L, sc->sep_sym) : NONE;
        size_t rec_i = logic_find_sym(L, rec_sym);
        for (size_t si = 0; si < L->n_syms; si++) {
            size_t cnt = L->sym_cnt[si];
            if (cnt < PAIR_COUNT) continue;
            size_t adj = 0;
            if (sep_i != NONE) adj += logic_bg_get(L, sep_i, si) + logic_bg_get(L, si, sep_i);
            if (rec_i != NONE) adj += logic_bg_get(L, rec_i, si) + logic_bg_get(L, si, rec_i);
            /* Topological boundary invariant: structural operators touch whitespace/newlines on >= 3/8 of their sides
             * (i.e. adj / (2 * cnt) >= 3/8  <=>  4 * adj >= 3 * cnt), whereas identifier letters live inside tokens (< 3/8). */
            if ((adj << PAIR_COUNT) >= (cnt + cnt + cnt)) sc->is_delim[si] = true;
        }
    }
    if (L->n_torsion) sc->wind = nought(L->n_torsion, sizeof *sc->wind);
    sc->at_line_start = true;
}

void holon_scope_free(HolonScope *sc) {
    free(sc->is_delim), free(sc->wind), free(sc->cur_tok), free(sc->prev_tok);
    for (size_t i = 0; i < sc->n_entries; i++) free(sc->entries[i].syms);
    free(sc->entries);
    memset(sc, 0, sizeof *sc);
}

static bool scope_sym_is_delim(const HolonScope *sc, size_t sym) {
    size_t idx = logic_find_sym(sc->logic, sym);
    return idx != NONE && sc->is_delim && sc->is_delim[idx];
}

void holon_scope_reset(HolonScope *sc) {
    if (sc->wind && sc->logic->n_torsion) memset(sc->wind, 0, sc->logic->n_torsion * sizeof *sc->wind);
    sc->total_wind = 0, sc->at_line_start = true, sc->line_indent = 0;
    sc->cur_len = 0, sc->prev_len = 0, sc->step_count = 0;
    for (size_t i = 0; i < sc->n_entries; i++) free(sc->entries[i].syms);
    sc->n_entries = 0;
    sc->blocked_closers = 0, sc->wormhole_hits = 0;
}

void holon_scope_step(HolonScope *sc, size_t sym) {
    const HolonLogic *L = sc->logic;
    sc->step_count++;
    bool was_in_wind = sc->total_wind > 0;
    for (size_t t = 0; t < L->n_torsion; t++) {
        if (sym == L->torsion[t].open_sym) sc->wind[t]++, sc->total_wind++;
        else if (sym == L->torsion[t].close_sym && sc->wind[t]) sc->wind[t]--, sc->total_wind--;
    }

    if (sym == sc->rec_sym) {
        sc->at_line_start = true, sc->line_indent = 0;
        sc->cur_len = 0, sc->prev_len = 0;
        return;
    }
    if (sc->at_line_start) {
        if (sym == sc->sep_sym) {
            sc->line_indent++;
            return;
        }
        sc->at_line_start = false;
        scope_unwind(sc, sc->line_indent);
    }

    bool is_sep = (sym == sc->sep_sym);
    bool is_tor = scope_is_torsion(L, sym);
    bool is_neck = scope_sym_is_delim(sc, sym);
    if (!is_sep && !is_tor && !is_neck) {
        scope_tok_push(&sc->cur_tok, &sc->cur_len, &sc->cur_cap, sym);
        return;
    }
    if (sc->cur_len > 0) {
        if (sc->cur_len > sc->prev_cap) {
            sc->prev_cap = room_past(sc->cur_len);
            sc->prev_tok = resized(sc->prev_tok, sc->prev_cap, sizeof *sc->prev_tok);
        }
        memcpy(sc->prev_tok, sc->cur_tok, sc->cur_len * sizeof *sc->cur_tok);
        sc->prev_len = sc->cur_len;
        sc->cur_len = 0;
    }
    /* Non-whitespace structural neck or torsion boundary binds the immediately preceding identifier span into active scope! */
    if (!is_sep && sc->prev_len > 0 && (sc->prev_len >= PAIR_COUNT || was_in_wind || is_tor)) {
        scope_bind(sc, sc->prev_tok, sc->prev_len, sc->line_indent);
        sc->prev_len = 0;
    }
}

size_t holon_scope_write_step(WavePortCavity *pc, HolonScope *sc) {
    const HolonLogic *L = sc->logic;
    wave_port_prepare_flow(pc);

    /* 1. Destructive interference (Torsion Gate): reflect unmatched close brackets BEFORE sigma-delta dealing. */
    for (size_t t = 0; t < L->n_torsion; t++) {
        if (!sc->wind[t]) {
            size_t pi = scope_find_port(pc, L->torsion[t].close_sym);
            if (pi != NONE && pc->flow_comb[pi] > 0) {
                pc->flow_comb[pi] = 0;
                sc->blocked_closers++;
            }
        }
    }

    /* 2. Constructive interference (Scoped Wormhole Boost): lock partial prefixes onto in-scope bound identifiers
     * without hijacking known corpus keywords on a single ambiguous letter. */
    size_t max_act_d = 0;
    for (size_t i = 0; i < pc->act_len; i++)
        if (pc->v_depth[pc->act[i]] > max_act_d) max_act_d = pc->v_depth[pc->act[i]];

    bool any_prefix_match = false;
    if (sc->n_entries > 0) {
        if (sc->cur_len > 0) {
            bool strong = (sc->cur_len >= PAIR_COUNT) || (max_act_d <= PAIR_COUNT);
            for (size_t i = 0; i < sc->n_entries; i++) {
                const HolonScopeEntry *e = &sc->entries[i];
                if (e->len <= sc->cur_len) continue;
                if (memcmp(e->syms, sc->cur_tok, sc->cur_len * sizeof *sc->cur_tok) != 0) continue;
                size_t pi = scope_find_port(pc, e->syms[sc->cur_len]);
                if (pi != NONE) {
                    size_t boost = strong ? (pc->unit << (PAIR_COUNT + 1)) : (pc->flow_comb[pi] >> 1);
                    if (boost) {
                        pc->flow_comb[pi] = h_sum(pc->flow_comb[pi], boost, "scoped wormhole prefix drive");
                        any_prefix_match = true;
                    }
                }
            }
        } else {
            for (size_t i = 0; i < sc->n_entries; i++) {
                const HolonScopeEntry *e = &sc->entries[i];
                if (e->len < PAIR_COUNT) continue;
                size_t pi = scope_find_port(pc, e->syms[0]);
                if (pi != NONE && pc->flow_comb[pi] > 0) {
                    pc->flow_comb[pi] = h_sum(pc->flow_comb[pi], pc->flow_comb[pi] >> PAIR_COUNT, "scoped wormhole onset drive");
                }
            }
        }
    }

    size_t sym = wave_port_commit_free(pc);
    if (any_prefix_match) {
        for (size_t i = 0; i < sc->n_entries; i++) {
            const HolonScopeEntry *e = &sc->entries[i];
            if (e->len > sc->cur_len && memcmp(e->syms, sc->cur_tok, sc->cur_len * sizeof *sc->cur_tok) == 0 &&
                e->syms[sc->cur_len] == sym) {
                sc->wormhole_hits++;
                break;
            }
        }
    }
    holon_scope_step(sc, sym);
    return sym;
}

/* ==========================================================================================================================
 * 6. Two-Level Speech/Sequence Holarchy (Holon 0: Vocal Tract <-> Holon 1: Rod-Landmark Syllable Holon)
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
    if (S->fast.manifold.kind != WAVE_MANIFOLD_CONTINUOUS || !S->fast.cavity.n_modes || !S->fast.packet_len) return;

    size_t n_pack = n / S->fast.packet_len;
    if (!n_pack) return;
    S->mode_seq = room_for(S->mode_seq, &S->seq_cap, n_pack, sizeof *S->mode_seq);
    size_t *rms_seq = nought(n_pack, sizeof *rms_seq);
    S->seq_len = wave_map_continuous_modes(&S->fast, x, n, S->mode_seq, rms_seq);

    /* Walk settled acoustic mode sequence through Rod receptor -> Holon 1 (deep coincidence + time-reversal cavity!). */
    size_t best_onset_idx = 0, best_onset_rms = 0;
    wave_port_reset(&S->slow);
    for (size_t pi = 0; pi < S->seq_len; pi++) {
        bool landmark = holon_rod_step(&S->rod, rms_seq[pi]);
        if (landmark && rms_seq[pi] > best_onset_rms && pi > CHAR_BIT) best_onset_rms = rms_seq[pi], best_onset_idx = pi;
        (void)wave_port_step(&S->slow, S->mode_seq[pi], true);
    }
    free(rms_seq);

    /* Save an 8-packet voiced syllable onset seed to prime Holon 1 during open-loop writing. */
    S->seed_len = CHAR_BIT;
    if (S->seed_len > S->seq_len) S->seed_len = S->seq_len;
    S->seed_modes = resized(S->seed_modes, S->seed_len ? S->seed_len : 1, sizeof *S->seed_modes);
    size_t s0 = best_onset_idx >= S->seed_len ? best_onset_idx - S->seed_len : 0;
    for (size_t i = 0; i < S->seed_len; i++) S->seed_modes[i] = S->mode_seq[s0 + i];
}

void holon_speech2_generate(HolonSpeech2 *S, size_t *out, size_t n_out) {
    if (!n_out || !S->fast.cavity.n_modes || !S->fast.packet_len) return;
    wave_port_reset(&S->slow);
    size_t cur_mode = 0;
    for (size_t i = 0; i < S->seed_len; i++) {
        cur_mode = S->seed_modes[i];
        (void)wave_port_step(&S->slow, cur_mode, false);
    }
    size_t n_packs = (n_out + S->fast.packet_len - 1) / S->fast.packet_len;
    size_t *seq = nought(n_packs, sizeof *seq);
    for (size_t pi = 0; pi < n_packs; pi++) {
        size_t nxt_mode = wave_port_step(&S->slow, NONE, false);
        if (nxt_mode >= S->fast.cavity.n_modes) nxt_mode = cur_mode;
        seq[pi] = nxt_mode, cur_mode = nxt_mode;
    }
    wave_synth_mode_seq(&S->fast, seq, n_packs, out, n_out);
    free(seq);
}

/* ==========================================================================================================================
 * 7. Three-Holon Cross-Modal Audio <-> Text Proper-Time Holarchy (HolonCrossModal)
 * ========================================================================================================================== */

void holon_cross_init(HolonCrossModal *C, Card *card) {
    memset(C, 0, sizeof *C);
    holon_speech2_init(&C->audio, card);
    wave_port_init(&C->text, C->audio.fast.unit);
    C->pause_rms = NONE;
}

void holon_cross_free(HolonCrossModal *C) {
    for (size_t v = 0; v < C->t2a_vcap; v++) free(C->t2a[v]);
    free(C->t2a), free(C->t2a_len), free(C->t2a_cap_e), free(C->t2a_tot);
    wave_port_free(&C->text);
    holon_speech2_free(&C->audio);
    memset(C, 0, sizeof *C);
}

static void cross_ensure_t2a(HolonCrossModal *C, size_t need_v) {
    if (need_v <= C->t2a_vcap) return;
    size_t old = C->t2a_vcap, cap = room_past(need_v);
    C->t2a = resized(C->t2a, cap, sizeof *C->t2a);
    C->t2a_len = resized(C->t2a_len, cap, sizeof *C->t2a_len);
    C->t2a_cap_e = resized(C->t2a_cap_e, cap, sizeof *C->t2a_cap_e);
    C->t2a_tot = resized(C->t2a_tot, cap, sizeof *C->t2a_tot);
    memset(C->t2a + old, 0, (cap - old) * sizeof *C->t2a);
    memset(C->t2a_len + old, 0, (cap - old) * sizeof *C->t2a_len);
    memset(C->t2a_cap_e + old, 0, (cap - old) * sizeof *C->t2a_cap_e);
    memset(C->t2a_tot + old, 0, (cap - old) * sizeof *C->t2a_tot);
    C->t2a_vcap = cap;
}

static void cross_t2a_add(HolonCrossModal *C, size_t v, size_t mode_k, size_t w) {
    cross_ensure_t2a(C, v + 1);
    WaveSparse **arr = &C->t2a[v];
    size_t *len = &C->t2a_len[v], *cap = &C->t2a_cap_e[v];
    C->t2a_tot[v] = h_sum(C->t2a_tot[v], w, "cross-modal conductance total");
    for (size_t i = 0; i < *len; i++) {
        if ((*arr)[i].key == mode_k) {
            (*arr)[i].w = h_sum((*arr)[i].w, w, "cross-modal conductance edge");
            return;
        }
    }
    if (*len == *cap) {
        size_t ncap = room_past(*len + 1);
        *arr = resized(*arr, ncap, sizeof **arr);
        *cap = ncap;
    }
    (*arr)[(*len)++] = (WaveSparse){.key = mode_k, .w = w};
}

static size_t cross_t2a_get(const HolonCrossModal *C, size_t v, size_t mode_k) {
    if (v >= C->t2a_vcap) return 0;
    for (size_t i = 0; i < C->t2a_len[v]; i++)
        if (C->t2a[v][i].key == mode_k) return C->t2a[v][i].w;
    return 0;
}

static void cross_snapshot_text(WavePortCavity *text, const size_t *txt, size_t n_txt, bool learn,
                                size_t **out_off, size_t **out_verts) {
    wave_port_reset(text);
    size_t *off = nought(n_txt + 1, sizeof *off);
    size_t vlen = 0, vcap = 0;
    size_t *verts = NULL;
    for (size_t pos = 0; pos < n_txt; pos++) {
        (void)wave_port_step(text, txt[pos], learn);
        off[pos] = vlen;
        for (size_t i = 0; i < text->act_len; i++) {
            size_t v = text->act[i];
            if (!v) continue;
            if (vlen == vcap) vcap = room_past(vlen + 1), verts = resized(verts, vcap, sizeof *verts);
            verts[vlen++] = v;
        }
    }
    off[n_txt] = vlen;
    *out_off = off, *out_verts = verts;
}

void holon_cross_feed_audio(HolonCrossModal *C, const size_t *pcm, size_t n_pcm) {
    if (!n_pcm) return;
    wave_ingest(&C->audio.fast, pcm, n_pcm);
}

void holon_cross_pair(HolonCrossModal *C, const size_t *pcm, size_t n_pcm, const size_t *txt, size_t n_txt) {
    if (!n_pcm || !n_txt || !C->audio.fast.cavity.n_modes || !C->audio.fast.packet_len) return;
    size_t n_pack = n_pcm / C->audio.fast.packet_len;
    if (!n_pack) return;

    size_t *m_seq = nought(n_pack, sizeof *m_seq);
    size_t *rms_seq = nought(n_pack, sizeof *rms_seq);
    n_pack = wave_map_continuous_modes(&C->audio.fast, pcm, n_pcm, m_seq, rms_seq);
    if (!n_pack) {
        free(m_seq), free(rms_seq);
        return;
    }

    /* Update Holon B's syllable cavity & Rod landmarks with utterance-reset boundary. */
    wave_port_reset(&C->audio.slow);
    unsigned __int128 rms_sum = 0;
    size_t best_onset_idx = 0, best_onset_rms = 0;
    for (size_t t = 0; t < n_pack; t++) {
        rms_sum += rms_seq[t];
        if (rms_seq[t] < C->pause_rms) C->pause_rms = rms_seq[t], C->pause_mode = m_seq[t];
        bool lm = holon_rod_step(&C->audio.rod, rms_seq[t]);
        if (lm && rms_seq[t] > best_onset_rms && t > CHAR_BIT) best_onset_rms = rms_seq[t], best_onset_idx = t;
        (void)wave_port_step(&C->audio.slow, m_seq[t], true);
    }
    if (!C->audio.seed_len && n_pack >= CHAR_BIT) {
        C->audio.seed_len = CHAR_BIT;
        C->audio.seed_modes = resized(C->audio.seed_modes, CHAR_BIT, sizeof *C->audio.seed_modes);
        size_t s0 = best_onset_idx >= CHAR_BIT ? best_onset_idx - CHAR_BIT : 0;
        for (size_t i = 0; i < CHAR_BIT; i++) C->audio.seed_modes[i] = m_seq[s0 + i];
    }

    /* Walk Holon A over paired clean transcript and snapshot active simplicial vertices at each position. */
    size_t *pos_off = NULL, *pos_verts = NULL;
    cross_snapshot_text(&C->text, txt, n_txt, true, &pos_off, &pos_verts);

    /* Intrinsic proper-time clock: cumulative active acoustic wave energy E_cum(t) above quiet floor (mean_rms / 4). */
    size_t mean_r = (size_t)(rms_sum / n_pack);
    size_t r_floor = mean_r >> PAIR_COUNT;
    size_t *ecum = nought(n_pack, sizeof *ecum);
    size_t etot = 0, n_act = 0;
    for (size_t t = 0; t < n_pack; t++) {
        size_t act = rms_seq[t] > r_floor ? rms_seq[t] - r_floor : 0;
        if (act) n_act++;
        etot = h_sum(etot, act, "proper-time cumulative energy");
        ecum[t] = etot;
    }
    C->total_active_pkts = h_sum(C->total_active_pkts, n_act, "cross-modal active packets");
    C->total_text_chars = h_sum(C->total_text_chars, n_txt, "cross-modal text chars");

    if (etot > 0) {
        cross_ensure_t2a(C, C->text.n_v);
        for (size_t t = 0; t < n_pack; t++) {
            /* Skip leading/trailing silence, but preserve interior inter-word pauses so spaces learn real dips! */
            if (rms_seq[t] <= r_floor && (!ecum[t] || ecum[t] >= etot)) continue;
            size_t pos = (size_t)(((unsigned __int128)ecum[t] * (n_txt - 1)) / etot);
            /* Shift +1 char for anticipatory coarticulation (centers active suffix around spoken segment). */
            size_t pos_c = pos + 1 < n_txt ? pos + 1 : n_txt - 1;
            size_t k_aud = m_seq[t];
            for (size_t vi = pos_off[pos_c]; vi < pos_off[pos_c + 1]; vi++) {
                size_t v = pos_verts[vi];
                size_t dep = C->text.v_depth[v];
                cross_t2a_add(C, v, k_aud, dep ? dep : 1);
            }
        }
    }

    free(ecum), free(pos_off), free(pos_verts), free(m_seq), free(rms_seq);
}

size_t holon_cross_resonance_score(HolonCrossModal *C, const size_t *pcm, size_t n_pcm, const size_t *txt, size_t n_txt) {
    if (!n_pcm || !n_txt || !C->audio.fast.cavity.n_modes || !C->audio.fast.packet_len) return 0;
    size_t n_pack = n_pcm / C->audio.fast.packet_len;
    if (!n_pack) return 0;

    size_t *m_seq = nought(n_pack, sizeof *m_seq);
    size_t *rms_seq = nought(n_pack, sizeof *rms_seq);
    n_pack = wave_map_continuous_modes(&C->audio.fast, pcm, n_pcm, m_seq, rms_seq);
    if (!n_pack) {
        free(m_seq), free(rms_seq);
        return 0;
    }

    size_t *pos_off = NULL, *pos_verts = NULL;
    cross_snapshot_text(&C->text, txt, n_txt, false, &pos_off, &pos_verts);

    unsigned __int128 rms_sum = 0;
    for (size_t t = 0; t < n_pack; t++) rms_sum += rms_seq[t];
    size_t r_floor = (size_t)(rms_sum / n_pack) >> PAIR_COUNT;
    size_t *ecum = nought(n_pack, sizeof *ecum);
    size_t etot = 0;
    for (size_t t = 0; t < n_pack; t++) {
        size_t act = rms_seq[t] > r_floor ? rms_seq[t] - r_floor : 0;
        etot = h_sum(etot, act, "resonance proper-time energy");
        ecum[t] = etot;
    }

    unsigned __int128 score_sum = 0;
    size_t n_act = 0;
    size_t unit = C->audio.fast.unit;
    if (etot > 0) {
        for (size_t t = 0; t < n_pack; t++) {
            if (rms_seq[t] <= r_floor) continue;
            size_t pos = (size_t)(((unsigned __int128)ecum[t] * (n_txt - 1)) / etot);
            size_t pos_c = pos + 1 < n_txt ? pos + 1 : n_txt - 1;
            size_t k_aud = m_seq[t];
            unsigned __int128 p_num = 0, p_den = 0;
            for (size_t vi = pos_off[pos_c]; vi < pos_off[pos_c + 1]; vi++) {
                size_t v = pos_verts[vi];
                if (v >= C->t2a_vcap || !C->t2a_tot[v]) continue;
                size_t dep = C->text.v_depth[v];
                size_t sw = (size_t)1 << (dep < CHAR_BIT ? dep : CHAR_BIT);
                size_t w = cross_t2a_get(C, v, k_aud);
                p_num += ((unsigned __int128)w * unit * sw) / C->t2a_tot[v];
                p_den += sw;
            }
            if (p_den) score_sum += (p_num * unit) / p_den;
            n_act++;
        }
    }
    free(ecum), free(pos_off), free(pos_verts), free(m_seq), free(rms_seq);
    return n_act ? (size_t)(score_sum / n_act) : 0;
}

size_t holon_cross_generate(HolonCrossModal *C, const size_t *prompt, size_t n_prompt,
                            size_t *out_txt, size_t max_txt, size_t *out_pcm, size_t n_out_pcm) {
    if (!n_out_pcm || !C->audio.fast.cavity.n_modes || !C->audio.fast.packet_len) return 0;
    size_t plen = C->audio.fast.packet_len;
    size_t n_packs = (n_out_pcm + plen - 1) / plen;
    size_t ppc = C->total_text_chars ? (C->total_active_pkts + (C->total_text_chars >> 1)) / C->total_text_chars : (CHAR_BIT >> 1);
    if (ppc < PAIR_COUNT) ppc = PAIR_COUNT;
    size_t n_chars = n_packs / ppc + CHAR_BIT;
    if (n_chars > max_txt) n_chars = max_txt;
    if (!n_chars) return 0;

    /* 1. Holon A writes coherent text (from prompt if given, else autonomously from utterance start) and snapshots active vertices. */
    wave_port_reset(&C->text);
    size_t *pos_off = nought(n_chars + 1, sizeof *pos_off);
    size_t vlen = 0, vcap = 0;
    size_t *pos_verts = NULL;
    for (size_t pos = 0; pos < n_chars; pos++) {
        size_t ch = (prompt && pos < n_prompt) ? prompt[pos] : NONE;
        if (ch != NONE) (void)wave_port_step(&C->text, ch, false);
        else ch = wave_port_step(&C->text, NONE, false);
        out_txt[pos] = ch;
        pos_off[pos] = vlen;
        for (size_t i = 0; i < C->text.act_len; i++) {
            size_t v = C->text.act[i];
            if (!v) continue;
            if (vlen == vcap) vcap = room_past(vlen + 1), pos_verts = resized(pos_verts, vcap, sizeof *pos_verts);
            pos_verts[vlen++] = v;
        }
    }
    pos_off[n_chars] = vlen;

    /* 2. Holon C constructively steers Holon B's smooth vocal-tract trajectory along Holon A's words! */
    wave_port_reset(&C->audio.slow);
    size_t cur_mode = 0;
    for (size_t i = 0; i < C->audio.seed_len; i++) {
        cur_mode = C->audio.seed_modes[i];
        (void)wave_port_step(&C->audio.slow, cur_mode, false);
    }
    size_t n_aud = C->audio.fast.cavity.n_modes, unit = C->audio.fast.unit;
    size_t *seq = nought(n_packs, sizeof *seq);
    size_t *cross_drive = nought(n_aud, sizeof *cross_drive);

    for (size_t t = 0; t < n_packs; t++) {
        size_t pos = t / ppc;
        size_t pos_c = pos + 1 < n_chars ? pos + 1 : n_chars - 1;
        memset(cross_drive, 0, n_aud * sizeof *cross_drive);
        size_t csum = 0;
        for (size_t vi = pos_off[pos_c]; vi < pos_off[pos_c + 1]; vi++) {
            size_t v = pos_verts[vi];
            if (v >= C->t2a_vcap || !C->t2a_tot[v]) continue;
            size_t dep = C->text.v_depth[v];
            size_t sw = (size_t)1 << (dep < CHAR_BIT ? dep : CHAR_BIT);
            for (size_t j = 0; j < C->t2a_len[v]; j++) {
                size_t mk = C->t2a[v][j].key;
                if (mk >= n_aud) continue;
                size_t contrib = (size_t)(((unsigned __int128)C->t2a[v][j].w * unit * sw) / C->t2a_tot[v]);
                cross_drive[mk] = h_sum(cross_drive[mk], contrib, "cross-modal steering drive");
                csum = h_sum(csum, contrib, "cross-modal steering sum");
            }
        }

        wave_port_prepare_flow(&C->audio.slow);
        if (csum > 0) {
            for (size_t pi = 0; pi < C->audio.slow.n_ports; pi++) {
                size_t mk = C->audio.slow.port_sym[pi];
                size_t nc = mk < n_aud ? (size_t)(((unsigned __int128)cross_drive[mk] * unit) / csum) : 0;
                size_t base = C->audio.slow.flow_comb[pi];
                size_t prod = (size_t)(((unsigned __int128)(base + (unit >> PAIR_COUNT)) * nc) / (unit >> 1));
                C->audio.slow.flow_comb[pi] = (base >> 1) + prod;
            }
        }
        size_t nxt_mode = wave_port_commit_free(&C->audio.slow);
        if (nxt_mode >= n_aud) nxt_mode = cur_mode;
        seq[t] = nxt_mode, cur_mode = nxt_mode;
    }

    /* 3. Passive Kelly-Lochbaum vocal tract synthesizes smooth continuous waveform along steered mode trajectory! */
    wave_synth_mode_seq(&C->audio.fast, seq, n_packs, out_pcm, n_out_pcm);
    free(cross_drive), free(seq), free(pos_verts), free(pos_off);
    return n_chars;
}
