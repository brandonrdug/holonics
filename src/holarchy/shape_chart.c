/* shape_chart.c: AlphaChart (cyclic Z/B, (Z/2)^k, Rings CRT, F_{2^61-1} multi-digit carry),
 * Smith mod-p & minor gcd, square-defect grokking, 4-corner wiggle, and ShapeEquiv merger.
 * Zero floats, zero signed types, zero fixed-width words, zero bare literals > 1, zero unary dials. */
#include "holarchy/shape_internal.h"

void sh_alpha_free(AlphaChart *ac) { free(ac->sym), free(ac->val), free(ac->inv), free(ac->sym_to_val), free(ac->sym_to_idx), *ac = (AlphaChart){0}; }
void sh_canon_free(CanonLaw *cl) { *cl = (CanonLaw){0}; }
void sh_op_free(CodecOpMap *op) {
    free(op->op_name), free(op->pi_to_canon), free(op->pi_from_canon);
    if (op->rel_ok) relation_free(&op->rel);
    if (op->act_ok) actions_free(&op->act);
    *op = (CodecOpMap){0};
}
size_t sh_bp_add_mod(size_t a, size_t b, size_t mod) {
    if (!mod) return 0;
    size_t wa = hold_places(a ? a : 1), wb = hold_places(b ? b : 1), wz = (wa > wb ? wa : wb) + 1, s = 0;
    span pa[SPAN_PLACES], pb[SPAN_PLACES], pz[SPAN_PLACES + 1];
    for (size_t k = 0; k < wa; k++) pa[k] = (span)((a >> k) & 1);
    for (size_t k = 0; k < wb; k++) pb[k] = (span)((b >> k) & 1);
    planes_add(pz, wz, pa, wa, pb, wb, 1);
    for (size_t k = 0; k < wz; k++) if (pz[k] & 1) s |= (size_t)1 << k;
    return s >= mod ? s - mod : s;
}
size_t sh_bp_sub_mod(size_t a, size_t b, size_t mod) { return mod ? sh_bp_add_mod(a, b ? mod - b : 0, mod) : 0; }
size_t sh_bp_xor(size_t a, size_t b) {
    size_t w = hold_places((a | b) ? (a | b) : 1), out = 0;
    for (size_t k = 0; k < w; k++) { span c = 0; if (plane_add((span)((a >> k) & 1), (span)((b >> k) & 1), &c) & 1) out |= (size_t)1 << k; }
    return out;
}
size_t sh_table_identity(const size_t *tbl, size_t R) {
    size_t best = NONE, bh = 0;
    for (size_t e = 0; e < R; e++) {
        size_t h = 0; bool ok = true;
        for (size_t a = 0; a < R && ok; a++) {
            size_t r1 = tbl[a * R + e], r2 = tbl[e * R + a];
            if (r1 != NONE) { if (r1 != a) ok = false; else h++; }
            if (r2 != NONE) { if (r2 != a) ok = false; else h++; }
        }
        if (ok && h >= SH_TWO && h > bh) best = e, bh = h;
    }
    return best;
}
bool sh_try_cyclic_chart(const size_t *tbl, size_t R, size_t e, size_t g, size_t *val) {
    bool *kn = nought(R, sizeof *kn), *us = nought(R, sizeof *us), ok = true, prog = true;
    kn[e] = true, val[e] = 0, us[0] = true, kn[g] = true, val[g] = 1, us[1] = true;
    for (size_t nk = SH_TWO; prog && ok && nk < R; ) {
        prog = false;
        for (size_t a = 0; a < R && ok; a++) for (size_t c = 0; c < R && ok; c++) {
            size_t z = tbl[a * R + c]; if (z == NONE || z >= R) continue;
            size_t ka = kn[a] ? 1 : 0, kc = kn[c] ? 1 : 0, kz = kn[z] ? 1 : 0;
            if (ka + kc + kz != SH_TWO) continue;
            size_t tg = (ka && kc) ? z : ((ka && kz) ? c : a);
            size_t v = (ka && kc) ? sh_bp_add_mod(val[a], val[c], R) : (ka && kz) ? sh_bp_sub_mod(val[z], val[a], R) : sh_bp_sub_mod(val[z], val[c], R);
            if (v >= R || us[v]) { ok = false; break; }
            kn[tg] = true, val[tg] = v, us[v] = true, nk++, prog = true;
        }
        if (nk == R) break;
    }
    size_t nk_ok = 0; for (size_t i = 0; i < R; i++) if (kn[i]) nk_ok++;
    free(kn), free(us);
    if (!ok || nk_ok != R) return false;
    size_t ver = 0;
    for (size_t a = 0; a < R; a++) for (size_t c = 0; c < R; c++) {
        size_t z = tbl[a * R + c]; if (z == NONE) continue;
        if (sh_bp_add_mod(val[a], val[c], R) != val[z]) return false;
        ver++;
    }
    return ver >= SH_MIN_SUP;
}
size_t sh_verify_xor_chart(const size_t *tbl, size_t R, const size_t *val) {
    if (R & (R - 1)) return 0;
    size_t v = 0;
    for (size_t a = 0; a < R; a++) for (size_t c = 0; c < R; c++) {
        size_t z = tbl[a * R + c]; if (z == NONE) continue;
        if (sh_bp_xor(val[a], val[c]) != val[z]) return 0;
        v++;
    }
    return v;
}
size_t sh_verify_sub_chart(const size_t *tbl, size_t R, const size_t *val) {
    size_t v = 0;
    for (size_t a = 0; a < R; a++) for (size_t c = 0; c < R; c++) {
        size_t z = tbl[a * R + c]; if (z == NONE) continue;
        if (sh_bp_sub_mod(val[a], val[c], R) != val[z]) return 0;
        v++;
    }
    return v;
}
bool sh_try_xor_only_chart(const size_t *tbl, size_t R, size_t e, size_t *val) {
    if (R < SH_TWO || (R & (R - 1))) return false;
    bool *in = nought(R, sizeof *in); size_t *mem = nought(R, sizeof *mem), nm = 0, bit = 1;
    in[e] = true, val[e] = 0, mem[nm++] = e;
    while (nm < R) {
        size_t g = NONE;
        for (size_t x = 0; x < R; x++) if (!in[x] && tbl[x * R + x] == e) { g = x; break; }
        if (g == NONE) { free(in), free(mem); return false; }
        for (size_t i = 0, pv = nm; i < pv; i++) {
            size_t y = tbl[mem[i] * R + g];
            if (y == NONE || in[y]) { free(in), free(mem); return false; }
            in[y] = true, val[y] = val[mem[i]] | bit, mem[nm++] = y;
        }
        bit <<= 1;
    }
    free(in), free(mem);
    return sh_verify_xor_chart(tbl, R, val) >= SH_MIN_SUP;
}
size_t sh_chart_seed_rings(AlphaChart *ac, const Rings *r) {
    if (!ac || !r || !r->n_ring) return 0;
    size_t per[SH_MAX_CRT], crt[SH_MAX_CRT], n = rings_export_phases(r, per, crt, SH_MAX_CRT);
    ac->n_crt = 0;
    for (size_t i = 0; i < n && ac->n_crt < SH_MAX_CRT; i++)
        if (!ac->alpha_len || !(ac->alpha_len % crt[i]) || !(per[i] % ac->alpha_len))
            ac->crt_factors[ac->n_crt++] = crt[i], ac->from_rings = true;
    return ac->n_crt;
}
bool sh_parse_int_chart(const AlphaChart *ac, const size_t *s, size_t len, Count *mag_out, bool *neg_out) {
    count_of(mag_out, 0); if (neg_out) *neg_out = false;
    if (!ac || !len || !ac->alpha_len) return false;
    size_t i = 0, base = ac->carry_base ? ac->carry_base : ac->alpha_len; bool neg = false;
    if (ac->turn_sym != NONE && s[0] == ac->turn_sym && len > 1) neg = true, i = 1;
    Count cb = {0}, tmp = {0}, d = {0}; count_of(&cb, base);
    for (; i < len; i++) {
        size_t dv = (ac->sym_to_val && s[i] < SH_BYTE) ? ac->sym_to_val[s[i]] : NONE;
        if (dv == NONE || dv >= base) { count_free(&cb), count_free(&tmp), count_free(&d); return false; }
        count_multiply(&tmp, mag_out, &cb), count_of(&d, dv), count_add(mag_out, &tmp, &d);
    }
    count_free(&cb), count_free(&tmp), count_free(&d);
    if (neg_out) *neg_out = (mag_out->n != 0) && neg;
    return true;
}
size_t sh_format_int_chart(const AlphaChart *ac, const Count *mag, bool neg, size_t *out, size_t cap) {
    if (!ac || !cap || !ac->alpha_len) return 0;
    size_t base = ac->carry_base ? ac->carry_base : ac->alpha_len, digs[SH_MAX_DIGITS], nd = 0, pos = 0;
    if (!mag || !mag->n) digs[nd++] = ac->inv[0];
    else {
        Count cur = {0}, cb = {0}, q = {0}, r = {0}; count_copy(&cur, mag), count_of(&cb, base);
        while (cur.n && nd < SH_MAX_DIGITS) {
            count_divide(&q, &r, &cur, &cb);
            size_t rv = r.n ? (size_t)r.limb[0] : 0;
            if (rv >= ac->alpha_len) { count_free(&cur), count_free(&cb), count_free(&q), count_free(&r); return 0; }
            digs[nd++] = ac->inv[rv], count_copy(&cur, &q);
        }
        count_free(&cur), count_free(&cb), count_free(&q), count_free(&r);
    }
    if (neg && mag && mag->n && ac->turn_sym != NONE) { if (pos >= cap) return 0; out[pos++] = ac->turn_sym; }
    if (pos + nd > cap) return 0;
    for (size_t i = nd; i-- > 0;) out[pos++] = digs[i];
    return pos;
}
static bool verify_pos_ex(const AlphaChart *ac, const CallForest *const *fs, const size_t *const *bufs,
                          size_t n_ex, bool is_sub, bool *carry_out, size_t *max_d_out) {
    bool carry = false; size_t md = 1, base = ac->carry_base ? ac->carry_base : ac->alpha_len;
    for (size_t i = 0; i < n_ex; i++) {
        const CallFrame *rf = &fs[i]->frame[fs[i]->root]; const size_t *b = bufs[i];
        if (rf->n_args != SH_TWO || !rf->n_outs) return false;
        Count va = {0}, vb = {0}, vc = {0}, ex = {0}; bool na = false, nb = false, nc = false, ne = false;
        bool ok = sh_parse_int_chart(ac, b + rf->args[0].off, rf->args[0].len, &va, &na) &&
                  sh_parse_int_chart(ac, b + rf->args[1].off, rf->args[1].len, &vb, &nb) &&
                  sh_parse_int_chart(ac, b + rf->outs[0].off, rf->outs[0].len, &vc, &nc);
        if (ok) {
            if (rf->args[0].len > md) md = rf->args[0].len;
            if (rf->args[1].len > md) md = rf->args[1].len;
            if (rf->outs[0].len > md) md = rf->outs[0].len;
            if (!is_sub && rf->outs[0].len > (rf->args[0].len > rf->args[1].len ? rf->args[0].len : rf->args[1].len)) carry = true;
            if (!is_sub && !na && !nb) {
                size_t l0 = rf->args[0].len, l1 = rf->args[1].len, ml = l0 < l1 ? l0 : l1;
                for (size_t d = 0; d < ml; d++)
                    if (ac->sym_to_val[b[rf->args[0].off + l0 - 1 - d]] + ac->sym_to_val[b[rf->args[1].off + l1 - 1 - d]] >= base) carry = true;
            }
            bool bn = nb; if (is_sub) bn = !nb;
            if (na == bn) count_add(&ex, &va, &vb), ne = ex.n ? na : false;
            else { Way w = SAME; count_difference(&ex, &w, &va, &vb); if (w == ABOVE) ne = na; else if (w == BELOW) ne = bn; else ne = false; }
            ok = (ne == nc) && (count_order(&ex, &vc) == SAME);
        }
        count_free(&va), count_free(&vb), count_free(&vc), count_free(&ex);
        if (!ok) return false;
    }
    if (carry_out) *carry_out = carry;
    if (max_d_out) *max_d_out = md;
    return true;
}
static bool solve_pos_m61(size_t R, size_t base, size_t turn_sym, const size_t *asym, const size_t *s2i, size_t K,
                          const CallForest *const *fs, const size_t *const *bufs, size_t n_ex, bool is_sub, size_t *val_out) {
    size_t p = f61_prime(), *M = nought(n_ex * R, sizeof *M), *pcol = nought(R, sizeof *pcol);
    for (size_t r = 0; r < n_ex; r++) {
        const CallFrame *rf = &fs[r]->frame[fs[r]->root]; const size_t *b = bufs[r];
        for (size_t part = 0; part < SH_THREE; part++) {
            BcSpan sp = part < SH_TWO ? rf->args[part] : rf->outs[0];
            bool neg = (part == SH_TWO) || (is_sub && part == 1); size_t st = 0, pw = 1;
            if (turn_sym != NONE && sp.len > 1 && b[sp.off] == turn_sym) neg = !neg, st = 1;
            for (size_t j = sp.len; j-- > st; pw = m61_mul(pw, base % p))
                if (b[sp.off + j] < K && s2i[b[sp.off + j]] != NONE)
                    M[r * R + s2i[b[sp.off + j]]] = neg ? m61_sub(M[r * R + s2i[b[sp.off + j]]], pw) : m61_add(M[r * R + s2i[b[sp.off + j]]], pw);
        }
    }
    size_t rank = m61_rref(n_ex, R, M, pcol); bool solved = false;
    if (rank + 1 == R) {
        bool *piv = nought(R, sizeof *piv); size_t f = 0, *w = nought(R, sizeof *w);
        for (size_t i = 0; i < rank; i++) piv[pcol[i]] = true;
        while (f < R && piv[f]) f++;
        free(piv), w[f] = 1;
        for (size_t i = 0; i < rank; i++) w[pcol[i]] = m61_sub(0, M[i * R + f]);
        for (size_t si = 0; si < R && !solved; si++) {
            if (!w[si]) continue;
            size_t inv = m61_inv(w[si]); bool *us = nought(R, sizeof *us), ok = true;
            for (size_t d = 0; d < R && ok; d++) {
                size_t v = m61_mul(w[d], inv);
                if (v >= R || us[v]) ok = false; else us[v] = true, val_out[d] = v;
            }
            free(us); if (!ok) continue;
            AlphaChart tmp = {.alpha_len = R, .sym = (size_t *)asym, .val = val_out, .turn_sym = turn_sym, .carry_base = base};
            tmp.inv = nought(R, sizeof *tmp.inv), tmp.sym_to_val = nought(K, sizeof *tmp.sym_to_val);
            for (size_t s = 0; s < K; s++) tmp.sym_to_val[s] = NONE;
            for (size_t d = 0; d < R; d++) tmp.inv[val_out[d]] = asym[d], tmp.sym_to_val[asym[d]] = val_out[d];
            solved = verify_pos_ex(&tmp, fs, bufs, n_ex, is_sub, NULL, NULL);
            free(tmp.inv), free(tmp.sym_to_val);
        }
        free(w);
    }
    free(pcol), free(M);
    return solved;
}
static size_t register_alpha(ShapeBody *b, size_t R, const size_t *asym, const size_t *vals, size_t K,
                             size_t turn_sym, bool has_carry, size_t md, const Rings *rings) {
    for (size_t i = 0; i < b->n_alpha; i++) {
        AlphaChart *ea = &b->alpha[i];
        if (ea->alpha_len == R && ea->turn_sym == turn_sym && ea->has_ring && sh_span_eq(ea->sym, R, asym, R) && sh_span_eq(ea->val, R, vals, R)) {
            if (has_carry) ea->has_carry_cocycle = true;
            if (md > ea->max_digits) ea->max_digits = md;
            return i;
        }
    }
    b->alpha = room_for(b->alpha, &b->alpha_cap, b->n_alpha + 1, sizeof *b->alpha);
    size_t aid = b->n_alpha++;
    AlphaChart *ac = &b->alpha[aid];
    *ac = (AlphaChart){.alpha_len = R, .sym = sh_dup_words(asym, R), .val = sh_dup_words(vals, R),
                       .inv = nought(R, sizeof *ac->inv), .sym_to_val = nought(K, sizeof *ac->sym_to_val),
                       .sym_to_idx = nought(K, sizeof *ac->sym_to_idx), .id_idx = NONE, .turn_sym = turn_sym,
                       .carry_base = R, .max_digits = md ? md : 1, .has_ring = true, .has_carry_cocycle = has_carry};
    for (size_t s = 0; s < K; s++) ac->sym_to_val[s] = ac->sym_to_idx[s] = NONE;
    for (size_t d = 0; d < R; d++) {
        ac->inv[vals[d]] = asym[d], ac->sym_to_val[asym[d]] = vals[d], ac->sym_to_idx[asym[d]] = d;
        if (!vals[d]) ac->id_idx = d;
    }
    if (rings) (void)sh_chart_seed_rings(ac, rings);
    return aid;
}
size_t sh_solve_positional_chart(ShapeEngine *se, const CallForest *const *fs, const size_t *const *bufs,
                                 size_t n_ex, size_t K, bool *is_sub_out, bool *is_mul_out) {
    if (is_sub_out) *is_sub_out = false; if (is_mul_out) *is_mul_out = false;
    ShapeBody *b = se->body;
    if (n_ex < SH_MIN_CARRY_EQ || !K) return NONE;
    for (size_t ai = 0; ai < b->n_alpha; ai++) {
        AlphaChart *ac = &b->alpha[ai];
        if (!ac->has_ring) continue;
        bool carry = false; size_t md = 1;
        if (verify_pos_ex(ac, fs, bufs, n_ex, false, &carry, &md)) { if (carry) ac->has_carry_cocycle = true; if (md > ac->max_digits) ac->max_digits = md; return ai; }
        if (verify_pos_ex(ac, fs, bufs, n_ex, true, &carry, &md)) { if (is_sub_out) *is_sub_out = true; if (carry) ac->has_carry_cocycle = true; if (md > ac->max_digits) ac->max_digits = md; return ai; }
        bool mul_ok = true;
        for (size_t i = 0; i < n_ex && mul_ok; i++) {
            const CallFrame *rf = &fs[i]->frame[fs[i]->root];
            if (rf->n_args != SH_TWO || !rf->n_outs) { mul_ok = false; break; }
            Count va = {0}, vb = {0}, vc = {0}, pr = {0}; bool na = false, nb = false, nc = false;
            bool ok = sh_parse_int_chart(ac, bufs[i] + rf->args[0].off, rf->args[0].len, &va, &na) &&
                      sh_parse_int_chart(ac, bufs[i] + rf->args[1].off, rf->args[1].len, &vb, &nb) &&
                      sh_parse_int_chart(ac, bufs[i] + rf->outs[0].off, rf->outs[0].len, &vc, &nc);
            if (ok) {
                count_multiply(&pr, &va, &vb);
                bool xn = na ? !nb : nb, s_ok = !pr.n || (xn == nc);
                ok = s_ok && count_order(&pr, &vc) == SAME;
            }
            count_free(&va), count_free(&vb), count_free(&vc), count_free(&pr), mul_ok = ok;
        }
        if (mul_ok) { if (is_mul_out) *is_mul_out = true; return ai; }
    }
    bool seen[SH_BYTE] = {0}, lo[SH_BYTE] = {0}, nlo[SH_BYTE] = {0};
    size_t lim = K < SH_BYTE ? K : SH_BYTE, R_all = 0, turn = NONE;
    for (size_t i = 0; i < n_ex; i++) {
        const CallFrame *rf = &fs[i]->frame[fs[i]->root]; const size_t *bf = bufs[i];
        for (size_t p = 0; p < SH_THREE; p++) {
            BcSpan sp = p < SH_TWO ? rf->args[p] : rf->outs[0];
            for (size_t j = 0; j < sp.len; j++) {
                size_t sy = bf[sp.off + j]; if (sy >= lim) return NONE;
                if (!seen[sy]) seen[sy] = true, R_all++;
                if (!j && sp.len > 1) lo[sy] = true; else nlo[sy] = true;
            }
        }
    }
    if (R_all < SH_TWO || R_all > (SH_SIXTEEN << 1)) return NONE;
    for (size_t s = 0; s < lim; s++) if (lo[s] && !nlo[s]) { turn = s; break; }
    size_t R = turn != NONE ? R_all - 1 : R_all;
    if (R < SH_TWO) return NONE;
    size_t *asym = nought(R, sizeof *asym), *s2i = nought(K, sizeof *s2i), *vals = nought(R, sizeof *vals), ai = 0;
    for (size_t s = 0; s < K; s++) s2i[s] = NONE;
    for (size_t s = 0; s < lim; s++) if (seen[s] && s != turn) s2i[s] = ai, asym[ai++] = s;
    bool ok_a = solve_pos_m61(R, R, turn, asym, s2i, K, fs, bufs, n_ex, false, vals);
    bool ok_s = !ok_a && solve_pos_m61(R, R, turn, asym, s2i, K, fs, bufs, n_ex, true, vals);
    size_t aid = NONE;
    if (ok_a || ok_s) {
        if (is_sub_out) *is_sub_out = ok_s;
        bool carry = false; size_t md = 1;
        AlphaChart tmp = {.alpha_len = R, .sym = asym, .val = vals, .turn_sym = turn, .carry_base = R};
        tmp.inv = nought(R, sizeof *tmp.inv), tmp.sym_to_val = nought(K, sizeof *tmp.sym_to_val);
        for (size_t s = 0; s < K; s++) tmp.sym_to_val[s] = NONE;
        for (size_t d = 0; d < R; d++) tmp.inv[vals[d]] = asym[d], tmp.sym_to_val[asym[d]] = vals[d];
        (void)verify_pos_ex(&tmp, fs, bufs, n_ex, ok_s, &carry, &md);
        free(tmp.inv), free(tmp.sym_to_val);
        aid = register_alpha(b, R, asym, vals, K, turn, carry, md, se->rings);
    }
    free(asym), free(s2i), free(vals);
    return aid;
}
void sh_measure_sq_defect(ShapeTelemetry *tel, const AlphaChart *ac, const size_t *tbl, size_t R, bool cyclic) {
    if (!tel || !ac || !tbl || R < SH_TWO || R > (SH_SIXTEEN << 1)) return;
    size_t st = 0, sn = 0;
    for (size_t a1 = 0; a1 < R; a1++) for (size_t a2 = a1 + 1; a2 < R; a2++)
        for (size_t b1 = 0; b1 < R; b1++) for (size_t b2 = b1 + 1; b2 < R; b2++) {
            size_t c11 = tbl[a1 * R + b1], c12 = tbl[a1 * R + b2], c21 = tbl[a2 * R + b1], c22 = tbl[a2 * R + b2];
            if (c11 == NONE || c12 == NONE || c21 == NONE || c22 == NONE) continue;
            size_t v11 = ac->val[c11], v12 = ac->val[c12], v21 = ac->val[c21], v22 = ac->val[c22];
            bool z = cyclic ? (sh_bp_add_mod(v11, v22, R) == sh_bp_add_mod(v12, v21, R)) : (v11 + v22 == v12 + v21);
            st++; if (!z) sn++;
        }
    if (st) {
        tel->sq_total += st, tel->sq_nonzero += sn;
        tel->sq_defect_q16 = (size_t)(((FieldWide)tel->sq_nonzero << HOLD_FRACTION) / tel->sq_total);
        if (tel->sq_total >= SH_FOUR && !tel->sq_nonzero) tel->grok_closed = true;
    }
}
void sh_measure_smith(ShapeTelemetry *tel, size_t base) {
    if (!tel || base < SH_TWO) return;
    size_t mat[1] = {base}, g = smith_minor_gcd(1, 1, mat, NULL, SH_FOUR);
    tel->smith_rank_p[0] = modp_rank_dense(1, 1, mat, NULL, SH_TWO);
    tel->smith_rank_p[1] = modp_rank_dense(1, 1, mat, NULL, SH_THREE);
    tel->smith_rank_p[SH_TWO] = modp_rank_dense(1, 1, mat, NULL, SH_FIVE);
    tel->smith_minor_gcd = tel->smith_minor_gcd ? smith_gcd(tel->smith_minor_gcd, g) : g;
}
void sh_measure_wiggle_ops(ShapeEngine *se) {
    ShapeBody *b = se->body; size_t sep = 0;
    for (size_t i = 0; i < b->n_ops; i++) {
        CodecOpMap *oi = &b->ops[i];
        if (oi->kind == ALU_NONE) continue;
        size_t R = b->alpha[oi->alpha_id].alpha_len, cy = 0, cn = 0;
        if (R < SH_TWO) continue;
        for (size_t a = 0; a < R && a < SH_SIXTEEN; a++) for (size_t c = a + 1; c < R && c < SH_SIXTEEN; c++) {
            size_t r1 = sh_eval_any_op(b, i, a, c), r2 = sh_eval_any_op(b, i, c, a);
            if (r1 == NONE || r2 == NONE) continue;
            if (r1 == r2) cy++; else cn++;
        }
        WiggleSig ws = {.comm_tested = (cy + cn) > 0, .is_commutative = cy > 0 && !cn};
        if (cn) ws.non_abelian = true, ws.n_commutators += cn, sep++;
        for (size_t j = i + 1; j < b->n_ops; j++) if (b->ops[j].alpha_id == oi->alpha_id && b->ops[j].kind != ALU_NONE) {
            bool hit = false;
            for (size_t x = 0; x < R && x < SH_EIGHT && !hit; x++) for (size_t y = 0; y < R && y < SH_EIGHT && !hit; y++) {
                size_t f = sh_eval_any_op(b, i, x, y), g = sh_eval_any_op(b, j, x, y);
                if (f == NONE || g == NONE) continue;
                size_t gf = sh_eval_any_op(b, j, f, y), fg = sh_eval_any_op(b, i, g, y);
                if (gf != NONE && fg != NONE && gf != fg) ws.non_abelian = true, ws.n_commutators++, sep++, hit = true;
            }
        }
        if (oi->canon_id != NONE && oi->canon_id < b->n_canon) {
            CanonLaw *cl = &b->canon[oi->canon_id];
            if (ws.comm_tested) cl->wiggle.comm_tested = true;
            cl->wiggle.is_commutative = cl->wiggle.comm_tested && !ws.non_abelian && cl->wiggle.is_commutative;
            if (ws.non_abelian) cl->wiggle.non_abelian = true;
            cl->wiggle.n_commutators += ws.n_commutators;
        }
    }
    se->tel.wiggles_separated += sep;
}
static ShapeKind sk_of(AluKind ak) {
    if (ak == ALU_ADD || ak == ALU_SUB || ak == ALU_AFFINE) return SHAPE_RING_LINEAR;
    if (ak == ALU_MUL || ak == ALU_DIV || ak == ALU_MOD) return SHAPE_RING_MUL;
    if (ak == ALU_XOR) return SHAPE_BITPLANE;
    return ak == ALU_ACTION ? SHAPE_CAYLEY_PERM : SHAPE_NONE;
}
size_t sh_canon_register_or_merge(ShapeEngine *se, size_t op_id) {
    ShapeBody *b = se->body; CodecOpMap *op = &b->ops[op_id];
    const AlphaChart *ac = &b->alpha[op->alpha_id]; ShapeKind sk = sk_of(op->kind);
    if (sk == SHAPE_NONE) return NONE;
    bool sig = ac->turn_sym != NONE;
    for (size_t ci = 0; ci < b->n_canon; ci++) {
        CanonLaw *cl = &b->canon[ci]; se->tel.n_equiv_probes++;
        bool cl_sig = cl->turn_sym != NONE;
        if (cl->kind != sk || cl->alu_kind != op->kind || cl->base != ac->alpha_len || cl_sig != sig) continue;
        const AlphaChart *ca = &b->alpha[cl->alpha_id]; size_t R = ac->alpha_len; bool exact = (ca->alpha_len == R);
        if (exact && op->kind == ALU_ACTION && op->act_ok) {
            size_t ref = NONE;
            for (size_t q = 0; q < b->n_ops; q++) if (q != op_id && b->ops[q].canon_id == ci && b->ops[q].act_ok) { ref = q; break; }
            exact = (ref != NONE);
            for (size_t x = 0; x < R && exact; x++) for (size_t y = 0; y < R && exact; y++) {
                size_t rx = sh_eval_any_op(b, op_id, ac->val[x], ac->val[y]), rr = sh_eval_any_op(b, ref, ac->val[x], ac->val[y]);
                if (rx == NONE || rx != rr) exact = false;
            }
        }
        if (!exact) continue;
        op->canon_id = ci, op->pi_len = R;
        free(op->pi_to_canon), free(op->pi_from_canon);
        op->pi_to_canon = nought(R, sizeof *op->pi_to_canon), op->pi_from_canon = nought(R, sizeof *op->pi_from_canon);
        for (size_t v = 0; v < R; v++) op->pi_to_canon[v] = ca->inv[v], op->pi_from_canon[v] = ac->inv[v];
        cl->support += op->support; if (ac->has_carry_cocycle) cl->has_carry_cocycle = true;
        se->tel.n_merged_pairs++;
        se->tel.shape_id_match_q16 = (size_t)(((FieldWide)se->tel.n_merged_pairs << HOLD_FRACTION) / se->tel.n_equiv_probes);
        return ci;
    }
    b->canon = room_for(b->canon, &b->canon_cap, b->n_canon + 1, sizeof *b->canon);
    size_t cid = b->n_canon++;
    b->canon[cid] = (CanonLaw){.canon_id = cid, .kind = sk, .alu_kind = op->kind, .alpha_id = op->alpha_id, .base = ac->alpha_len,
                               .turn_sym = ac->turn_sym, .has_carry_cocycle = ac->has_carry_cocycle, .is_echo = op->is_echo, .support = op->support,
                               .wiggle = {.comm_tested = true, .is_commutative = (op->kind == ALU_ADD || op->kind == ALU_MUL || op->kind == ALU_XOR)}};
    op->canon_id = cid, se->tel.n_canon_laws = b->n_canon;
    return cid;
}
bool sh_try_bridge_transfer(ShapeEngine *se, size_t cid, const size_t *onm, size_t ol,
                            const CallForest *const *fs, const size_t *const *bufs, size_t n_ex) {
    ShapeBody *b = se->body;
    if (n_ex < SH_TWO || !b->n_canon) return false;
    for (size_t ci = 0; ci < b->n_canon; ci++) {
        const CanonLaw *cl = &b->canon[ci];
        if (cl->kind != SHAPE_RING_LINEAR) continue;
        if (verify_pos_ex(&b->alpha[cl->alpha_id], fs, bufs, n_ex, cl->alu_kind == ALU_SUB, NULL, NULL)) {
            b->ops = room_for(b->ops, &b->ops_cap, b->n_ops + 1, sizeof *b->ops);
            b->ops[b->n_ops++] = (CodecOpMap){.codec_id = cid, .op_name = sh_dup_words(onm, ol), .op_len = ol,
                                              .canon_id = ci, .alpha_id = cl->alpha_id, .kind = cl->alu_kind,
                                              .comp1 = NONE, .comp2 = NONE, .support = n_ex};
            b->canon[ci].support += n_ex, se->tel.n_equiv_probes++, se->tel.n_merged_pairs++;
            se->tel.shape_id_match_q16 = (size_t)(((FieldWide)se->tel.n_merged_pairs << HOLD_FRACTION) / se->tel.n_equiv_probes);
            return true;
        }
    }
    return false;
}
