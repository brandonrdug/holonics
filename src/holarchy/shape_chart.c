/* shape_chart.c: AlphaChart (cyclic Z/B, (Z/2)^k, Rings CRT, F_{2^61-1} multi-digit carry),
 * Smith mod-p & minor gcd, square-defect grokking, 4-corner wiggle, and ShapeEquiv merger.
 * Zero floats, zero signed types, zero fixed-width words, zero bare literals > 1, zero unary dials. */
#include "holarchy/shape_internal.h"

void sh_alpha_free(AlphaChart *ac) { free(ac->sym), free(ac->val), free(ac->inv), free(ac->sym_to_val), free(ac->sym_to_idx), *ac = (AlphaChart){0}; }
void sh_canon_free(CanonLaw *cl) { *cl = (CanonLaw){0}; }
void sh_op_free(CodecOpMap *op) { free(op->op_name), free(op->pi_to_canon), free(op->pi_from_canon), free(op->tbl); if (op->rel_ok) relation_free(&op->rel); if (op->act_ok) actions_free(&op->act); *op = (CodecOpMap){0}; }
void sh_def_free(DefLaw *dl) { free(dl->fname), free(dl->p0), free(dl->p1), free(dl->body_buf), *dl = (DefLaw){0}; }
size_t sh_bp_add_mod(size_t a, size_t b, size_t mod) {
    if (!mod) return 0; size_t wa = hold_places(a ? a : 1), wb = hold_places(b ? b : 1), wz = (wa > wb ? wa : wb) + 1, s = 0; span pa[SPAN_PLACES], pb[SPAN_PLACES], pz[SPAN_PLACES + 1];
    for (size_t k = 0; k < wa; k++) pa[k] = (span)((a >> k) & 1); for (size_t k = 0; k < wb; k++) pb[k] = (span)((b >> k) & 1);
    planes_add(pz, wz, pa, wa, pb, wb, 1); for (size_t k = 0; k < wz; k++) if (pz[k] & 1) s |= (size_t)1 << k;
    return s >= mod ? s - mod : s; }
size_t sh_bp_sub_mod(size_t a, size_t b, size_t mod) { return mod ? sh_bp_add_mod(a, b ? mod - b : 0, mod) : 0; }
size_t sh_bp_xor(size_t a, size_t b) {
    size_t w = hold_places((a | b) ? (a | b) : 1), out = 0;
    for (size_t k = 0; k < w; k++) { span c = 0; if (plane_add((span)((a >> k) & 1), (span)((b >> k) & 1), &c) & 1) out |= (size_t)1 << k; }
    return out; }
size_t sh_table_identity(const size_t *tbl, size_t R) {
    size_t best = NONE, bh = 0;
    for (size_t e = 0; e < R; e++) {
        size_t h = 0; bool ok = true;
        for (size_t a = 0; a < R && ok; a++) {
            size_t r1 = tbl[a * R + e], r2 = tbl[e * R + a];
            if (r1 != NONE) { if (r1 != a) ok = false; else h++; }
            if (r2 != NONE) { if (r2 != a) ok = false; else h++; } }
        if (ok && h >= SH_TWO && h > bh) best = e, bh = h; }
    return best; }
bool sh_try_cyclic_chart(const size_t *tbl, size_t R, size_t e, size_t g, size_t *val) {
    bool *kn = nought(R, sizeof *kn), *us = nought(R, sizeof *us), ok = true, prog = true; kn[e] = true, val[e] = 0, us[0] = true, kn[g] = true, val[g] = 1, us[1] = true;
    for (size_t nk = SH_TWO; prog && ok && nk < R; ) {
        prog = false;
        for (size_t a = 0; a < R && ok; a++) for (size_t c = 0; c < R && ok; c++) {
            size_t z = tbl[a * R + c]; if (z == NONE || z >= R) continue; size_t ka = kn[a] ? 1 : 0, kc = kn[c] ? 1 : 0, kz = kn[z] ? 1 : 0; if (ka + kc + kz != SH_TWO) continue;
            size_t tg = (ka && kc) ? z : ((ka && kz) ? c : a), v = (ka && kc) ? sh_bp_add_mod(val[a], val[c], R) : (ka && kz) ? sh_bp_sub_mod(val[z], val[a], R) : sh_bp_sub_mod(val[z], val[c], R);
            if (v >= R || us[v]) { ok = false; break; }
            kn[tg] = true, val[tg] = v, us[v] = true, nk++, prog = true; }
        if (nk == R) break; }
    size_t nk_ok = 0, ver = 0; for (size_t i = 0; i < R; i++) if (kn[i]) nk_ok++; free(kn), free(us); if (!ok || nk_ok != R) return false;
    for (size_t a = 0; a < R; a++) for (size_t c = 0; c < R; c++) if (tbl[a * R + c] != NONE) { if (sh_bp_add_mod(val[a], val[c], R) != val[tbl[a * R + c]]) return false; ver++; }
    return ver >= SH_MIN_SUP; }
size_t sh_verify_xor_chart(const size_t *tbl, size_t R, const size_t *val) {
    if (R & (R - 1)) return 0; size_t v = 0;
    for (size_t a = 0; a < R; a++) for (size_t c = 0; c < R; c++) if (tbl[a * R + c] != NONE) { if (sh_bp_xor(val[a], val[c]) != val[tbl[a * R + c]]) return 0; v++; }
    return v; }
size_t sh_verify_sub_chart(const size_t *tbl, size_t R, const size_t *val) {
    size_t v = 0;
    for (size_t a = 0; a < R; a++) for (size_t c = 0; c < R; c++) if (tbl[a * R + c] != NONE) { if (sh_bp_sub_mod(val[a], val[c], R) != val[tbl[a * R + c]]) return 0; v++; }
    return v; }
bool sh_try_xor_only_chart(const size_t *tbl, size_t R, size_t e, size_t *val) {
    if (R < SH_TWO || (R & (R - 1))) return false; bool *in = nought(R, sizeof *in); size_t *mem = nought(R, sizeof *mem), nm = 0, bit = 1; in[e] = true, val[e] = 0, mem[nm++] = e;
    while (nm < R) {
        size_t g = NONE;
        for (size_t x = 0; x < R; x++) if (!in[x] && tbl[x * R + x] == e) { g = x; break; }
        if (g == NONE) { free(in), free(mem); return false; }
        for (size_t i = 0, pv = nm; i < pv; i++) {
            size_t y = tbl[mem[i] * R + g];
            if (y == NONE || in[y]) { free(in), free(mem); return false; }
            in[y] = true, val[y] = val[mem[i]] | bit, mem[nm++] = y; }
        bit <<= 1; }
    free(in), free(mem); return sh_verify_xor_chart(tbl, R, val) >= SH_MIN_SUP; }
size_t sh_chart_seed_rings(AlphaChart *ac, const Rings *r) {
    if (!ac || !r || !r->n_ring) return 0; size_t per[SH_MAX_CRT], crt[SH_MAX_CRT], n = rings_export_phases(r, per, crt, SH_MAX_CRT); ac->n_crt = 0;
    for (size_t i = 0; i < n && ac->n_crt < SH_MAX_CRT; i++)
        if (!ac->alpha_len || !(ac->alpha_len % crt[i]) || !(per[i] % ac->alpha_len))
            ac->crt_factors[ac->n_crt++] = crt[i], ac->from_rings = true;
    return ac->n_crt; }
bool sh_parse_int_chart(const AlphaChart *ac, const size_t *s, size_t len, Count *mag_out, bool *neg_out) {
    count_of(mag_out, 0); if (neg_out) *neg_out = false; if (!ac || !len || !ac->alpha_len || (!ac->has_ring && len > 1)) return false;
    size_t i = 0, base = ac->carry_base ? ac->carry_base : ac->alpha_len; bool neg = false; if (ac->turn_sym != NONE && s[0] == ac->turn_sym && len > 1) neg = true, i = 1;
    Count cb = {0}, tmp = {0}, d = {0}; count_of(&cb, base);
    for (; i < len; i++) {
        size_t dv = (ac->sym_to_val && s[i] < SH_BYTE) ? ac->sym_to_val[s[i]] : NONE;
        if (dv == NONE || dv >= base) { count_free(&cb), count_free(&tmp), count_free(&d); return false; }
        count_multiply(&tmp, mag_out, &cb), count_of(&d, dv), count_add(mag_out, &tmp, &d); }
    count_free(&cb), count_free(&tmp), count_free(&d); if (neg_out) *neg_out = (mag_out->n != 0) && neg;
    return true; }
size_t sh_format_int_chart(const AlphaChart *ac, const Count *mag, bool neg, size_t *out, size_t cap) {
    if (!ac || !cap || !ac->alpha_len) return 0; size_t base = ac->carry_base ? ac->carry_base : ac->alpha_len, digs[SH_MAX_DIGITS], nd = 0, pos = 0;
    if (!mag || !mag->n) { if (ac->inv[0] == NONE) return 0; digs[nd++] = ac->inv[0]; }
    else {
        Count cur = {0}, cb = {0}, q = {0}, r = {0}; count_copy(&cur, mag), count_of(&cb, base);
        while (cur.n && nd < SH_MAX_DIGITS) {
            count_divide(&q, &r, &cur, &cb); size_t rv = r.n ? (size_t)r.limb[0] : 0;
            if (rv >= ac->alpha_len || ac->inv[rv] == NONE) { count_free(&cur), count_free(&cb), count_free(&q), count_free(&r); return 0; }
            digs[nd++] = ac->inv[rv], count_copy(&cur, &q); }
        count_free(&cur), count_free(&cb), count_free(&q), count_free(&r); }
    if (neg && mag && mag->n && ac->turn_sym != NONE) { if (pos >= cap) return 0; out[pos++] = ac->turn_sym; }
    if (pos + nd > cap) return 0; for (size_t i = nd; i-- > 0;) out[pos++] = digs[i];
    return pos; }
static bool verify_ex_mode(const AlphaChart *ac, const CallForest *const *fs, const size_t *const *bufs, size_t n_ex, bool is_sub, size_t mod_m, bool *carry_out, size_t *max_d_out) {
    bool carry = false; size_t md = 1, base = ac->carry_base ? ac->carry_base : ac->alpha_len; if (mod_m && mod_m < SH_TWO) return false;
    for (size_t i = 0; i < n_ex; i++) {
        const CallFrame *rf = &fs[i]->frame[fs[i]->root]; const size_t *b = bufs[i]; if (rf->n_args != SH_TWO || !rf->n_outs) return false;
        if (mod_m) {
            if (rf->args[0].len != 1 || rf->args[1].len != 1 || rf->outs[0].len != 1) return false;
            size_t s0 = b[rf->args[0].off], s1 = b[rf->args[1].off], s2 = b[rf->outs[0].off];
            size_t va = (ac->sym_to_val && s0 < SH_BYTE) ? ac->sym_to_val[s0] : NONE, vb = (ac->sym_to_val && s1 < SH_BYTE) ? ac->sym_to_val[s1] : NONE, vc = (ac->sym_to_val && s2 < SH_BYTE) ? ac->sym_to_val[s2] : NONE;
            if (va >= mod_m || vb >= mod_m || vc >= mod_m || (is_sub ? sh_bp_sub_mod(va, vb, mod_m) : sh_bp_add_mod(va, vb, mod_m)) != vc) return false; continue; }
        Count va = {0}, vb = {0}, vc = {0}, ex = {0}; bool na = false, nb = false, nc = false, ne = false;
        bool ok = sh_parse_int_chart(ac, b + rf->args[0].off, rf->args[0].len, &va, &na) && sh_parse_int_chart(ac, b + rf->args[1].off, rf->args[1].len, &vb, &nb) && sh_parse_int_chart(ac, b + rf->outs[0].off, rf->outs[0].len, &vc, &nc);
        if (ok) {
            if (rf->args[0].len > md) md = rf->args[0].len; if (rf->args[1].len > md) md = rf->args[1].len; if (rf->outs[0].len > md) md = rf->outs[0].len;
            if (!is_sub && rf->outs[0].len > (rf->args[0].len > rf->args[1].len ? rf->args[0].len : rf->args[1].len)) carry = true;
            if (!is_sub && !na && !nb) for (size_t l0 = rf->args[0].len, l1 = rf->args[1].len, ml = l0 < l1 ? l0 : l1, d = 0; d < ml; d++)
                if (ac->sym_to_val[b[rf->args[0].off + l0 - 1 - d]] + ac->sym_to_val[b[rf->args[1].off + l1 - 1 - d]] >= base) carry = true;
            bool bn = (is_sub != nb);
            if (na == bn) count_add(&ex, &va, &vb), ne = ex.n ? na : false;
            else { Way w = SAME; count_difference(&ex, &w, &va, &vb); ne = w == ABOVE ? na : (w == BELOW ? bn : false); }
            ok = (ne == nc) && (count_order(&ex, &vc) == SAME); }
        count_free(&va), count_free(&vb), count_free(&vc), count_free(&ex); if (!ok) return false; }
    if (carry_out) *carry_out = carry; if (max_d_out) *max_d_out = md; return true; }
static bool verify_pos_ex(const AlphaChart *ac, const CallForest *const *fs, const size_t *const *bufs, size_t n_ex, bool is_sub, bool *carry_out, size_t *max_d_out) { return verify_ex_mode(ac, fs, bufs, n_ex, is_sub, 0, carry_out, max_d_out); }
bool sh_verify_mod_ex(const AlphaChart *ac, const CallForest *const *fs, const size_t *const *bufs, size_t n_ex, bool is_sub, size_t mod_m) { return verify_ex_mode(ac, fs, bufs, n_ex, is_sub, mod_m, NULL, NULL); }
static bool solve_pos_m61(size_t R, size_t base, size_t turn_sym, const size_t *asym, const size_t *s2i, size_t K,
                          const CallForest *const *fs, const size_t *const *bufs, size_t n_ex, bool is_sub, size_t *val_out) {
    size_t p = f61_prime(), *M = nought(n_ex * R, sizeof *M), *pcol = nought(R, sizeof *pcol);
    for (size_t r = 0; r < n_ex; r++) {
        const CallFrame *rf = &fs[r]->frame[fs[r]->root]; const size_t *b = bufs[r];
        for (size_t part = 0; part < SH_THREE; part++) {
            BcSpan sp = part < SH_TWO ? rf->args[part] : rf->outs[0]; bool neg = (part == SH_TWO) || (is_sub && part == 1); size_t st = 0, pw = 1;
            if (turn_sym != NONE && sp.len > 1 && b[sp.off] == turn_sym) neg = !neg, st = 1;
            for (size_t j = sp.len; j-- > st; pw = m61_mul(pw, base % p))
                if (b[sp.off + j] < K && s2i[b[sp.off + j]] != NONE)
                    M[r * R + s2i[b[sp.off + j]]] = neg ? m61_sub(M[r * R + s2i[b[sp.off + j]]], pw) : m61_add(M[r * R + s2i[b[sp.off + j]]], pw); }
    }
    size_t rank = m61_rref(n_ex, R, M, pcol); bool solved = false;
    if (rank + 1 == R) {
        bool *piv = nought(R, sizeof *piv); size_t f = 0, *w = nought(R, sizeof *w); for (size_t i = 0; i < rank; i++) piv[pcol[i]] = true;
        while (f < R && piv[f]) f++; free(piv), w[f] = 1;
        for (size_t i = 0; i < rank; i++) w[pcol[i]] = m61_sub(0, M[i * R + f]);
        for (size_t si = 0; si < R && !solved; si++) {
            if (!w[si]) continue; size_t inv = m61_inv(w[si]); bool *us = nought(R, sizeof *us), ok = true;
            for (size_t d = 0; d < R && ok; d++) {
                size_t v = m61_mul(w[d], inv); if (v >= R || us[v]) ok = false; else us[v] = true, val_out[d] = v;
            }
            free(us); if (!ok) continue;
            AlphaChart tmp = {.alpha_len = R, .sym = (size_t *)asym, .val = val_out, .turn_sym = turn_sym, .carry_base = base};
            tmp.inv = nought(R, sizeof *tmp.inv), tmp.sym_to_val = nought(K, sizeof *tmp.sym_to_val); for (size_t s = 0; s < K; s++) tmp.sym_to_val[s] = NONE;
            for (size_t d = 0; d < R; d++) tmp.inv[val_out[d]] = asym[d], tmp.sym_to_val[asym[d]] = val_out[d];
            solved = verify_pos_ex(&tmp, fs, bufs, n_ex, is_sub, NULL, NULL); free(tmp.inv), free(tmp.sym_to_val); }
        free(w); }
    free(pcol), free(M); return solved; }
static size_t register_alpha(ShapeBody *b, size_t R, const size_t *asym, const size_t *vals, size_t K, size_t turn_sym, bool has_carry, size_t md, const Rings *rings) {
    for (size_t i = 0; i < b->n_alpha; i++) {
        AlphaChart *ea = &b->alpha[i];
        if (ea->alpha_len == R && ea->turn_sym == turn_sym && ea->has_ring && sh_span_eq(ea->sym, R, asym, R) && sh_span_eq(ea->val, R, vals, R)) {
            if (has_carry) ea->has_carry_cocycle = true; if (md > ea->max_digits) ea->max_digits = md; return i; } }
    b->alpha = room_for(b->alpha, &b->alpha_cap, b->n_alpha + 1, sizeof *b->alpha); size_t aid = b->n_alpha++; AlphaChart *ac = &b->alpha[aid];
    *ac = (AlphaChart){.alpha_len = R, .sym = sh_dup_words(asym, R), .val = sh_dup_words(vals, R), .inv = nought(R, sizeof *ac->inv), .sym_to_val = nought(K, sizeof *ac->sym_to_val),
                       .sym_to_idx = nought(K, sizeof *ac->sym_to_idx), .id_idx = NONE, .turn_sym = turn_sym, .carry_base = R, .max_digits = md ? md : 1, .has_ring = true, .has_carry_cocycle = has_carry};
    for (size_t s = 0; s < K; s++) ac->sym_to_val[s] = ac->sym_to_idx[s] = NONE;
    for (size_t d = 0; d < R; d++) { ac->inv[vals[d]] = asym[d], ac->sym_to_val[asym[d]] = vals[d], ac->sym_to_idx[asym[d]] = d; if (!vals[d]) ac->id_idx = d; }
    if (rings) (void)sh_chart_seed_rings(ac, rings); return aid; }
static size_t collect_single_tbl(const CallForest *const *fs, const size_t *const *bufs, size_t n_ex, size_t K, size_t *asym_out, size_t **s2i_out, size_t **tbl_out, size_t **rev_out, size_t max_r) {
    bool seen[SH_BYTE] = {0}; size_t lim = K < SH_BYTE ? K : SH_BYTE, R = 0;
    for (size_t i = 0; i < n_ex; i++) {
        const CallFrame *rf = &fs[i]->frame[fs[i]->root]; const size_t *b = bufs[i]; if (rf->n_args != SH_TWO || !rf->n_outs || rf->args[0].len != 1 || rf->args[1].len != 1 || rf->outs[0].len != 1) return 0;
        size_t sy[SH_THREE] = {b[rf->args[0].off], b[rf->args[1].off], b[rf->outs[0].off]};
        for (size_t q = 0; q < SH_THREE; q++) { if (sy[q] >= lim) return 0; if (!seen[sy[q]]) seen[sy[q]] = true, R++; } }
    if (R < SH_TWO || R > max_r) return 0; size_t *s2i = nought(K, sizeof *s2i), *tbl = nought(R * R, sizeof *tbl), *rev = rev_out ? nought(R * R, sizeof *rev) : NULL, ai = 0;
    for (size_t s = 0; s < K; s++) s2i[s] = NONE; for (size_t s = 0; s < lim; s++) if (seen[s]) s2i[s] = ai, asym_out[ai++] = s;
    for (size_t q = 0; q < R * R; q++) { tbl[q] = NONE; if (rev) rev[q] = NONE; }
    for (size_t i = 0; i < n_ex; i++) {
        const CallFrame *rf = &fs[i]->frame[fs[i]->root]; const size_t *b = bufs[i]; size_t ia = s2i[b[rf->args[0].off]], ib = s2i[b[rf->args[1].off]], ic = s2i[b[rf->outs[0].off]];
        if ((tbl[ia * R + ib] != NONE && tbl[ia * R + ib] != ic) || (rev && rev[ic * R + ib] != NONE && rev[ic * R + ib] != ia)) { free(s2i), free(tbl), free(rev); return 0; }
        tbl[ia * R + ib] = ic; if (rev) rev[ic * R + ib] = ia; }
    *s2i_out = s2i, *tbl_out = tbl; if (rev_out) *rev_out = rev; return R; }
static void measure_ex_sq_defect(ShapeTelemetry *tel, const AlphaChart *ac, const CallForest *const *fs, const size_t *const *bufs, size_t n_ex, size_t mod_m) {
    size_t R = mod_m ? mod_m : (ac ? ac->alpha_len : 0); if (!tel || !ac || R < SH_TWO || R > (SH_SIXTEEN << 1)) return;
    size_t vt[(SH_SIXTEEN << 1) * (SH_SIXTEEN << 1)]; for (size_t q = 0; q < R * R; q++) vt[q] = NONE;
    for (size_t i = 0; i < n_ex; i++) {
        const CallFrame *rf = &fs[i]->frame[fs[i]->root]; const size_t *b = bufs[i]; if (rf->n_args != SH_TWO || !rf->n_outs || rf->args[0].len != 1 || rf->args[1].len != 1 || rf->outs[0].len != 1) continue;
        size_t s0 = b[rf->args[0].off], s1 = b[rf->args[1].off], s2 = b[rf->outs[0].off], va = (ac->sym_to_val && s0 < SH_BYTE) ? ac->sym_to_val[s0] : NONE, vb = (ac->sym_to_val && s1 < SH_BYTE) ? ac->sym_to_val[s1] : NONE, vc = (ac->sym_to_val && s2 < SH_BYTE) ? ac->sym_to_val[s2] : NONE;
        if (va < R && vb < R && vc < R) vt[va * R + vb] = vc; }
    sh_measure_sq_defect(tel, NULL, vt, R, mod_m != 0); }
size_t sh_solve_mod_chart(ShapeEngine *se, const CallForest *const *fs, const size_t *const *bufs, size_t n_ex, size_t K, bool *is_sub_out, size_t *mod_out) {
    ShapeBody *b = se->body; if (is_sub_out) *is_sub_out = false; if (mod_out) *mod_out = 0; if (n_ex < SH_THREE || !K) return NONE;
    size_t asym[SH_SIXTEEN << 1], *s2i = NULL, *tbl = NULL, *rev = NULL, R = collect_single_tbl(fs, bufs, n_ex, K, asym, &s2i, &tbl, &rev, SH_SIXTEEN << 1); if (!R) return NONE;
    size_t best_ai = NONE, best_m = 0; bool best_sub = false;
    for (size_t ai = 0; ai < b->n_alpha; ai++) {
        const AlphaChart *ac = &b->alpha[ai]; if (!ac->has_ring) continue; size_t mv = 0; bool all_in = true;
        for (size_t q = 0; q < R && all_in; q++) { size_t v = ac->sym_to_val[asym[q]]; if (v == NONE) all_in = false; else if (v > mv) mv = v; }
        if (!all_in) continue; size_t cands[SH_TWO] = {ac->alpha_len, mv + 1}, nc = (mv + 1 >= SH_TWO && mv + 1 < ac->alpha_len) ? SH_TWO : 1;
        for (size_t ci = 0; ci < nc; ci++) {
            size_t m = cands[ci]; if ((ci && n_ex < SH_MIN_CARRY_EQ) || m <= best_m) continue;
            if (sh_verify_mod_ex(ac, fs, bufs, n_ex, false, m)) { best_ai = ai, best_m = m, best_sub = false; break; }
            if (sh_verify_mod_ex(ac, fs, bufs, n_ex, true, m)) { best_ai = ai, best_m = m, best_sub = true; break; } } }
    if (best_ai == NONE) for (size_t ai = 0; ai < b->n_alpha && best_ai == NONE; ai++) {
        const AlphaChart *ac = &b->alpha[ai]; if (!ac->has_ring || ac->alpha_len <= R || (ac->alpha_len % R)) continue;
        size_t qv[SH_SIXTEEN << 1]; bool us[SH_SIXTEEN << 1] = {0}, ok = true;
        for (size_t q = 0; q < R && ok; q++) { size_t v = ac->sym_to_val[asym[q]]; if (v == NONE || us[v % R]) ok = false; else qv[q] = v % R, us[qv[q]] = true; }
        for (size_t mode = 0; ok && mode < SH_TWO && best_ai == NONE; mode++) {
            bool mok = true;
            for (size_t ia = 0; ia < R && mok; ia++) for (size_t ib = 0; ib < R && mok; ib++) if (tbl[ia * R + ib] != NONE && (mode ? sh_bp_sub_mod(qv[ia], qv[ib], R) : sh_bp_add_mod(qv[ia], qv[ib], R)) != qv[tbl[ia * R + ib]]) mok = false;
            if (mok) best_ai = register_alpha(b, R, asym, qv, K, NONE, false, 1, se->rings), best_m = R, best_sub = (mode == 1); } }
    if (best_ai != NONE) { measure_ex_sq_defect(&se->tel, &b->alpha[best_ai], fs, bufs, n_ex, best_m); free(s2i), free(tbl), free(rev); if (is_sub_out) *is_sub_out = best_sub; if (mod_out) *mod_out = best_m; return best_ai; }
    size_t aid = NONE;
    if (n_ex >= SH_MIN_CARRY_EQ) {
        size_t *vals = nought(R, sizeof *vals);
        for (size_t mode = 0; mode < SH_TWO && aid == NONE; mode++) {
            const size_t *t = mode ? rev : tbl; size_t e = sh_table_identity(t, R); if (e == NONE) continue;
            for (size_t g = 0; g < R && aid == NONE; g++) {
                if (g == e || !sh_try_cyclic_chart(t, R, e, g, vals) || (mode && sh_verify_sub_chart(tbl, R, vals) < SH_MIN_SUP)) continue;
                aid = register_alpha(b, R, asym, vals, K, NONE, false, 1, se->rings); sh_measure_sq_defect(&se->tel, &b->alpha[aid], tbl, R, true);
                if (is_sub_out) *is_sub_out = (mode == 1); if (mod_out) *mod_out = R; } }
        free(vals); }
    free(s2i), free(tbl), free(rev); return aid; }
static void accum_nest_cf(const CallForest *cf, size_t fid, const size_t *buf, size_t sign, size_t *row, size_t R, const size_t *s2i, const size_t *const *onm, const size_t *oln, size_t no, size_t mask) {
    const CallFrame *f = &cf->frame[fid]; size_t oi = NONE;
    for (size_t k = 0; k < no; k++) if (sh_span_eq(onm[k], oln[k], buf + f->op.off, f->op.len)) { oi = k; break; }
    size_t s1 = (oi != NONE && ((mask >> oi) & 1)) ? (sign ? R - sign : 0) : sign;
    for (size_t k = 0; k < SH_TWO; k++) {
        size_t cs = k ? s1 : sign;
        if (f->arg_frame[k] != NONE) accum_nest_cf(cf, f->arg_frame[k], buf, cs, row, R, s2i, onm, oln, no, mask);
        else { size_t ix = s2i[buf[f->args[k].off]]; row[ix] = (row[ix] + cs) % R; }
    }
}
static size_t modp_bal_sols(size_t rows, size_t cols, const size_t *mat, size_t p, size_t **out_vecs, size_t max_sol) {
    size_t *M = nought(rows * cols, sizeof *M), *pcol = nought(cols, sizeof *pcol), *fcol = nought(cols, sizeof *fcol), r = 0, nf = 0; for (size_t i = 0; i < rows * cols; i++) M[i] = mat[i] % p;
    for (size_t c = 0; c < cols && r < rows; c++) {
        size_t piv = r; while (piv < rows && !M[piv * cols + c]) piv++;
        if (piv == rows) { fcol[nf++] = c; continue; }
        if (piv != r) for (size_t k = c; k < cols; k++) { size_t t = M[r * cols + k]; M[r * cols + k] = M[piv * cols + k], M[piv * cols + k] = t; }
        pcol[r] = c; size_t inv = modp_inv(M[r * cols + c], p); for (size_t k = c; k < cols; k++) M[r * cols + k] = modp_mul(M[r * cols + k], inv, p);
        for (size_t i = 0; i < rows; i++) {
            if (i == r || !M[i * cols + c]) continue; size_t f = M[i * cols + c]; M[i * cols + c] = 0;
            for (size_t k = c + 1; k < cols; k++) M[i * cols + k] = modp_sub(M[i * cols + k], modp_mul(f, M[r * cols + k], p), p); }
        r++; }
    for (size_t c = 0; c < cols; c++) {
        bool isp = false; for (size_t i = 0; i < r && !isp; i++) isp = (pcol[i] == c); bool isf = false; for (size_t j = 0; j < nf && !isf; j++) isf = (fcol[j] == c); if (!isp && !isf) fcol[nf++] = c;
    }
    size_t nsol = 0, tot = 1, target = cols / p;
    if (!nf || (cols % p)) { free(M), free(pcol), free(fcol); return 0; }
    for (size_t j = 0; j < nf; j++) { if (tot > (SH_BYTE << SH_FOUR) / p) { tot = 0; break; } tot *= p; }
    size_t *w = nought(cols, sizeof *w), *hc = nought(p, sizeof *hc);
    for (size_t idx = 1; idx < tot && nsol < max_sol; idx++) {
        size_t tmp = idx; memset(w, 0, cols * sizeof *w), memset(hc, 0, p * sizeof *hc); for (size_t j = 0; j < nf; j++) w[fcol[j]] = tmp % p, tmp /= p;
        for (size_t i = 0; i < r; i++) {
            size_t sum = 0; for (size_t j = 0; j < nf; j++) sum = (sum + modp_mul(M[i * cols + fcol[j]], w[fcol[j]], p)) % p;
            w[pcol[i]] = sum ? p - sum : 0; }
        bool bal = true; for (size_t c = 0; c < cols && bal; c++) if (++hc[w[c]] > target) bal = false;
        if (bal) out_vecs[nsol++] = sh_dup_words(w, cols); }
    free(M), free(pcol), free(fcol), free(w), free(hc); return nsol; }
static bool crt_pick_bij(size_t np, const size_t *ps, const size_t *ns, size_t ***sols, size_t R, size_t *val) {
    size_t idx[SH_EIGHT] = {0}; bool *us = nought(R, sizeof *us);
    for (;;) {
        memset(us, 0, R * sizeof *us); bool ok = true;
        for (size_t j = 0; j < R && ok; j++) {
            size_t x = 0, mod = 1;
            for (size_t q = 0; q < np; q++) {
                size_t p = ps[q], r = sols[q][idx[q]][j], inv = modp_inv(mod % p, p); size_t k = modp_mul(modp_sub(r, x % p, p), inv, p); x += mod * k, mod *= p;
            }
            if (x >= R || us[x]) ok = false; else us[x] = true, val[j] = x; }
        if (ok) { free(us); return true; }
        size_t q = 0; while (q < np && ++idx[q] >= ns[q]) idx[q] = 0, q++;
        if (q == np) break; }
    free(us); return false; }
bool sh_solve_nested_mod(ShapeEngine *se, size_t cid, const CallForest *const *fs, const size_t *const *bufs, size_t n_ex, size_t K) {
    ShapeBody *b = se->body; if (n_ex < SH_MIN_CARRY_EQ || !K) return false;
    bool seen[SH_BYTE] = {0}; size_t lim = K < SH_BYTE ? K : SH_BYTE, R = 0, no = 0;
    const size_t *onm[SH_FOUR] = {0}; size_t oln[SH_FOUR] = {0}, max_r = SH_SIXTEEN << 1;
    for (size_t i = 0; i < n_ex; i++) {
        const CallForest *cf = fs[i]; const size_t *bf = bufs[i]; const CallFrame *rf = &cf->frame[cf->root]; if (!rf->n_outs || rf->outs[0].len != 1 || bf[rf->outs[0].off] >= lim) return false;
        if (!seen[bf[rf->outs[0].off]]) seen[bf[rf->outs[0].off]] = true, R++;
        for (size_t f = 0; f < cf->n_frames; f++) {
            const CallFrame *fr = &cf->frame[f]; if (fr->n_args != SH_TWO) return false; bool fd = false; for (size_t k = 0; k < no && !fd; k++) fd = sh_span_eq(onm[k], oln[k], bf + fr->op.off, fr->op.len);
            if (!fd) { if (no >= SH_FOUR) return false; onm[no] = bf + fr->op.off, oln[no++] = fr->op.len; }
            for (size_t a = 0; a < SH_TWO; a++) if (fr->arg_frame[a] == NONE) {
                if (fr->args[a].len != 1 || bf[fr->args[a].off] >= lim) return false;
                if (!seen[bf[fr->args[a].off]]) seen[bf[fr->args[a].off]] = true, R++; }
        }
    }
    if (!no || R < SH_TWO || R > max_r) return false; size_t ps[SH_EIGHT], np = 0, rem = R;
    for (size_t d = SH_TWO; d <= rem && np < SH_EIGHT; d++) if (!(rem % d)) { ps[np++] = d, rem /= d; if (!(rem % d)) return false; }
    if (rem != 1 || !np) return false; size_t *asym = nought(R, sizeof *asym), *s2i = nought(K, sizeof *s2i), *val = nought(R, sizeof *val), ai = 0;
    for (size_t s = 0; s < K; s++) s2i[s] = NONE; for (size_t s = 0; s < lim; s++) if (seen[s]) s2i[s] = ai, asym[ai++] = s;
    size_t *mat = nought(n_ex * R, sizeof *mat), n_masks = (size_t)1 << no, best_m = NONE;
    for (size_t mask = 0; mask < n_masks && best_m == NONE; mask++) {
        memset(mat, 0, n_ex * R * sizeof *mat);
        for (size_t r = 0; r < n_ex; r++) {
            size_t *row = mat + r * R, oi = s2i[bufs[r][fs[r]->frame[fs[r]->root].outs[0].off]]; accum_nest_cf(fs[r], fs[r]->root, bufs[r], 1, row, R, s2i, onm, oln, no, mask); row[oi] = (row[oi] + R - 1) % R;
        }
        size_t **sols[SH_EIGHT], ns[SH_EIGHT] = {0}; bool all_p = true;
        for (size_t q = 0; q < np; q++) {
            sols[q] = nought(SH_BYTE, sizeof *sols[q]);
            if (all_p) { ns[q] = modp_bal_sols(n_ex, R, mat, ps[q], sols[q], SH_BYTE); if (!ns[q]) all_p = false; }
        }
        if (all_p && crt_pick_bij(np, ps, ns, sols, R, val)) best_m = mask;
        for (size_t q = 0; q < np; q++) { for (size_t k = 0; k < ns[q]; k++) free(sols[q][k]); free(sols[q]); }
    }
    free(mat);
    if (best_m == NONE) { free(asym), free(s2i), free(val); return false; }
    size_t aid = register_alpha(b, R, asym, val, K, NONE, false, 1, se->rings);
    for (size_t k = 0; k < no; k++) {
        AluKind ak = ((best_m >> k) & 1) ? ALU_SUB : ALU_ADD; b->ops = room_for(b->ops, &b->ops_cap, b->n_ops + 1, sizeof *b->ops); size_t oid = b->n_ops++;
        b->ops[oid] = (CodecOpMap){.codec_id = cid, .op_name = sh_dup_words(onm[k], oln[k]), .op_len = oln[k],
                                   .canon_id = NONE, .alpha_id = aid, .mod_m = R, .kind = ak, .comp1 = NONE, .comp2 = NONE, .support = n_ex};
        (void)sh_canon_register_or_merge(se, oid); }
    sh_measure_smith(&se->tel, R), free(asym), free(s2i), free(val); return true; }
static bool tbl_latin_ok(const size_t *t, size_t R) {
    for (size_t i = 0; i < R; i++) {
        bool rs[SH_SIXTEEN] = {0}, cs[SH_SIXTEEN] = {0};
        for (size_t j = 0; j < R; j++) {
            size_t rv = t[i * R + j], cv = t[j * R + i];
            if (rv != NONE) { if (rv >= R || rs[rv]) return false; rs[rv] = true; }
            if (cv != NONE) { if (cv >= R || cs[cv]) return false; cs[cv] = true; } } }
    return true; }
static bool tbl_set_chk(size_t *t, size_t R, size_t i, size_t j, size_t v, bool *ch) {
    if (v >= R) return false; if (t[i * R + j] != NONE) return t[i * R + j] == v; return t[i * R + j] = v, *ch = true, true; }
static bool complete_group_tbl(size_t *t, size_t R) {
    if (R < SH_TWO || R > SH_SIXTEEN || !tbl_latin_ok(t, R)) return false; bool ch = true;
    while (ch) {
        ch = false;
        for (size_t i = 0; i < R; i++) {
            size_t mr = NONE, mc = NONE, nr = 0, nc = 0, xr = 0, xc = 0, ur = 0, uc = 0;
            for (size_t j = 0; j < R; j++) { if (t[i * R + j] == NONE) nr++, mr = j; else ur |= (size_t)1 << t[i * R + j]; if (t[j * R + i] == NONE) nc++, mc = j; else uc |= (size_t)1 << t[j * R + i]; }
            if (nr == 1) { for (size_t v = 0; v < R; v++) if (!(ur & ((size_t)1 << v))) xr = v; if (!tbl_set_chk(t, R, i, mr, xr, &ch)) return false; }
            if (nc == 1) { for (size_t v = 0; v < R; v++) if (!(uc & ((size_t)1 << v))) xc = v; if (!tbl_set_chk(t, R, mc, i, xc, &ch)) return false; } }
        size_t e = sh_table_identity(t, R);
        if (e != NONE) {
            for (size_t a = 0; a < R; a++) if (!tbl_set_chk(t, R, a, e, a, &ch) || !tbl_set_chk(t, R, e, a, a, &ch)) return false;
            for (size_t a = 0; a < R; a++) for (size_t b = 0; b < R; b++) if (t[a * R + b] == e && !tbl_set_chk(t, R, b, a, e, &ch)) return false; }
        for (size_t a = 0; a < R; a++) for (size_t b = 0; b < R; b++) {
            size_t ab = t[a * R + b];
            for (size_t c = 0; c < R; c++) {
                size_t bc = t[b * R + c];
                if (ab != NONE && bc != NONE) {
                    size_t l = t[ab * R + c], r = t[a * R + bc]; if (l != NONE && r != NONE && l != r) return false;
                    if (l != NONE && r == NONE && !tbl_set_chk(t, R, a, bc, l, &ch)) return false;
                    if (r != NONE && l == NONE && !tbl_set_chk(t, R, ab, c, r, &ch)) return false; }
                if (ab != NONE && t[ab * R + c] != NONE && bc == NONE) { size_t tg = t[ab * R + c], xh = NONE, hx = 0; for (size_t x = 0; x < R; x++) if (t[a * R + x] == tg) xh = x, hx++; if (hx == 1 && !tbl_set_chk(t, R, b, c, xh, &ch)) return false; }
                if (bc != NONE && t[a * R + bc] != NONE && ab == NONE) { size_t tg = t[a * R + bc], xh = NONE, hx = 0; for (size_t x = 0; x < R; x++) if (t[x * R + c] == tg) xh = x, hx++; if (hx == 1 && !tbl_set_chk(t, R, a, b, xh, &ch)) return false; } } }
        if (!tbl_latin_ok(t, R)) return false; }
    return true; }
size_t sh_solve_cayley_op(ShapeEngine *se, const CallForest *const *fs, const size_t *const *bufs, size_t n_ex, size_t K, Actions *act_out, size_t **tbl_out, size_t *order_out) {
    ShapeBody *b = se->body; if (tbl_out) *tbl_out = NULL; if (n_ex < SH_MIN_SUP || !K) return NONE;
    size_t asym[SH_SIXTEEN], *s2i = NULL, *tbl = NULL, R = collect_single_tbl(fs, bufs, n_ex, K, asym, &s2i, &tbl, NULL, SH_SIXTEEN); if (!R) return NONE;
    size_t *comp = sh_dup_words(tbl, R * R); bool grp = complete_group_tbl(comp, R); if (grp) memcpy(tbl, comp, R * R * sizeof *tbl); free(comp); size_t aid = NONE;
    for (size_t i = 0; i < b->n_alpha && aid == NONE; i++) if (b->alpha[i].alpha_len == R && sh_span_eq(b->alpha[i].sym, R, asym, R)) aid = i;
    if (aid == NONE) { size_t *vals = nought(R, sizeof *vals); for (size_t q = 0; q < R; q++) vals[q] = q; aid = register_alpha(b, R, asym, vals, K, NONE, false, 1, se->rings); b->alpha[aid].has_ring = false, b->alpha[aid].id_idx = sh_table_identity(tbl, R); free(vals); }
    const AlphaChart *ac = &b->alpha[aid]; size_t *ctbl = nought(R * R, sizeof *ctbl), obs = 0; for (size_t q = 0; q < R * R; q++) ctbl[q] = NONE; actions_init(act_out, SH_TWO, R);
    for (size_t ia = 0; ia < R; ia++) for (size_t ib = 0; ib < R; ib++) if (tbl[ia * R + ib] != NONE) {
        size_t xa = ac->sym_to_idx[asym[ia]], xb = ac->sym_to_idx[asym[ib]], xc = ac->sym_to_idx[asym[tbl[ia * R + ib]]], x[SH_TWO] = {xa, xb}; ctbl[xa * R + xb] = xc, (void)actions_read(act_out, x, xc), obs++; }
    free(s2i), free(tbl);
    if (obs >= SH_MIN_SUP && !act_out->ambiguous && (grp || (act_out->tested >= SH_MIN_SUP && act_out->right == act_out->tested))) { if (tbl_out) *tbl_out = ctbl; else free(ctbl); if (order_out) *order_out = R; return aid; }
    free(ctbl), actions_free(act_out); return NONE; }
size_t sh_solve_positional_chart(ShapeEngine *se, const CallForest *const *fs, const size_t *const *bufs, size_t n_ex, size_t K, bool *is_sub_out, bool *is_mul_out, bool need_witness) {
    if (is_sub_out) *is_sub_out = false; if (is_mul_out) *is_mul_out = false; ShapeBody *b = se->body; if (n_ex < SH_MIN_CARRY_EQ || !K) return NONE;
    for (size_t ai = 0; ai < b->n_alpha; ai++) {
        AlphaChart *ac = &b->alpha[ai]; if (!ac->has_ring) continue; bool carry = false, mul_ok = true; size_t md = 1, mul_md = 1;
        if (verify_pos_ex(ac, fs, bufs, n_ex, false, &carry, &md) && (!need_witness || carry || md >= SH_TWO)) { if (carry) ac->has_carry_cocycle = true; if (md > ac->max_digits) ac->max_digits = md; return measure_ex_sq_defect(&se->tel, ac, fs, bufs, n_ex, 0), ai; }
        if (verify_pos_ex(ac, fs, bufs, n_ex, true, &carry, &md) && (!need_witness || carry || md >= SH_TWO)) { if (is_sub_out) *is_sub_out = true; if (carry) ac->has_carry_cocycle = true; if (md > ac->max_digits) ac->max_digits = md; return measure_ex_sq_defect(&se->tel, ac, fs, bufs, n_ex, 0), ai; }
        for (size_t i = 0; i < n_ex && mul_ok; i++) {
            const CallFrame *rf = &fs[i]->frame[fs[i]->root]; if (rf->n_args != SH_TWO || !rf->n_outs) { mul_ok = false; break; }
            if (rf->args[0].len > mul_md) mul_md = rf->args[0].len; if (rf->args[1].len > mul_md) mul_md = rf->args[1].len; if (rf->outs[0].len > mul_md) mul_md = rf->outs[0].len;
            Count va = {0}, vb = {0}, vc = {0}, pr = {0}; bool na = false, nb = false, nc = false;
            bool ok = sh_parse_int_chart(ac, bufs[i] + rf->args[0].off, rf->args[0].len, &va, &na) && sh_parse_int_chart(ac, bufs[i] + rf->args[1].off, rf->args[1].len, &vb, &nb) && sh_parse_int_chart(ac, bufs[i] + rf->outs[0].off, rf->outs[0].len, &vc, &nc);
            if (ok) { count_multiply(&pr, &va, &vb); ok = (!pr.n || (na != nb) == nc) && count_order(&pr, &vc) == SAME; }
            count_free(&va), count_free(&vb), count_free(&vc), count_free(&pr), mul_ok = ok; }
        if (mul_ok && (!need_witness || mul_md >= SH_TWO)) { if (is_mul_out) *is_mul_out = true; return ai; } }
    bool seen[SH_BYTE] = {0}, lo[SH_BYTE] = {0}, nlo[SH_BYTE] = {0}; size_t lim = K < SH_BYTE ? K : SH_BYTE, R_all = 0, turn = NONE;
    for (size_t i = 0; i < n_ex; i++) {
        const CallFrame *rf = &fs[i]->frame[fs[i]->root]; const size_t *bf = bufs[i];
        for (size_t p = 0; p < SH_THREE; p++) { BcSpan sp = p < SH_TWO ? rf->args[p] : rf->outs[0]; for (size_t j = 0; j < sp.len; j++) { size_t sy = bf[sp.off + j]; if (sy >= lim) return NONE; if (!seen[sy]) seen[sy] = true, R_all++; if (!j && sp.len > 1) lo[sy] = true; else nlo[sy] = true; } } }
    if (R_all < SH_TWO || R_all > (SH_SIXTEEN << 1)) return NONE;
    for (size_t s = 0; s < lim; s++) if (lo[s] && !nlo[s]) { turn = s; break; }
    size_t R = turn != NONE ? R_all - 1 : R_all; if (R < SH_TWO) return NONE;
    size_t *asym = nought(R, sizeof *asym), *s2i = nought(K, sizeof *s2i), *vals = nought(R, sizeof *vals), ai = 0, aid = NONE; for (size_t s = 0; s < K; s++) s2i[s] = NONE;
    for (size_t s = 0; s < lim; s++) if (seen[s] && s != turn) s2i[s] = ai, asym[ai++] = s;
    bool ok_a = solve_pos_m61(R, R, turn, asym, s2i, K, fs, bufs, n_ex, false, vals), ok_s = !ok_a && solve_pos_m61(R, R, turn, asym, s2i, K, fs, bufs, n_ex, true, vals);
    if (ok_a || ok_s) {
        bool carry = false; size_t md = 1; AlphaChart tmp = {.alpha_len = R, .sym = asym, .val = vals, .turn_sym = turn, .carry_base = R, .inv = nought(R, sizeof(size_t)), .sym_to_val = nought(K, sizeof(size_t))};
        for (size_t s = 0; s < K; s++) tmp.sym_to_val[s] = NONE; for (size_t d = 0; d < R; d++) tmp.inv[vals[d]] = asym[d], tmp.sym_to_val[asym[d]] = vals[d];
        (void)verify_pos_ex(&tmp, fs, bufs, n_ex, ok_s, &carry, &md); free(tmp.inv), free(tmp.sym_to_val);
        if (!need_witness || carry || md >= SH_TWO) { if (is_sub_out) *is_sub_out = ok_s; aid = register_alpha(b, R, asym, vals, K, turn, carry, md, se->rings); measure_ex_sq_defect(&se->tel, &b->alpha[aid], fs, bufs, n_ex, 0); } }
    free(asym), free(s2i), free(vals); return aid; }
void sh_measure_sq_defect(ShapeTelemetry *tel, const AlphaChart *ac, const size_t *tbl, size_t R, bool cyclic) {
    if (!tel || !tbl || R < SH_TWO || R > (SH_SIXTEEN << 1)) return; size_t st = 0, sn = 0;
    for (size_t a1 = 0; a1 < R; a1++) for (size_t a2 = a1 + 1; a2 < R; a2++)
        for (size_t b1 = 0; b1 < R; b1++) for (size_t b2 = b1 + 1; b2 < R; b2++) {
            size_t c11 = tbl[a1 * R + b1], c12 = tbl[a1 * R + b2], c21 = tbl[a2 * R + b1], c22 = tbl[a2 * R + b2]; if (c11 == NONE || c12 == NONE || c21 == NONE || c22 == NONE) continue;
            size_t v11 = ac ? ac->val[c11] : c11, v12 = ac ? ac->val[c12] : c12, v21 = ac ? ac->val[c21] : c21, v22 = ac ? ac->val[c22] : c22;
            bool z = cyclic ? (sh_bp_add_mod(v11, v22, R) == sh_bp_add_mod(v12, v21, R)) : (v11 + v22 == v12 + v21);
            st++; if (!z) sn++; }
    if (st) { tel->sq_total += st, tel->sq_nonzero += sn, tel->sq_defect_q16 = (size_t)(((FieldWide)tel->sq_nonzero << HOLD_FRACTION) / tel->sq_total); if (tel->sq_total >= SH_FOUR && !tel->sq_nonzero) tel->grok_closed = true; } }
void sh_measure_smith(ShapeTelemetry *tel, size_t base) {
    if (!tel || base < SH_TWO) return; size_t mat[1] = {base}, g = smith_minor_gcd(1, 1, mat, NULL, SH_FOUR);
    tel->smith_rank_p[0] = modp_rank_dense(1, 1, mat, NULL, SH_TWO), tel->smith_rank_p[1] = modp_rank_dense(1, 1, mat, NULL, SH_THREE), tel->smith_rank_p[SH_TWO] = modp_rank_dense(1, 1, mat, NULL, SH_FIVE);
    tel->smith_minor_gcd = tel->smith_minor_gcd ? smith_gcd(tel->smith_minor_gcd, g) : g; }
void sh_measure_wiggle_ops(ShapeEngine *se) {
    ShapeBody *b = se->body; size_t sep = 0;
    for (size_t i = 0; i < b->n_ops; i++) {
        CodecOpMap *oi = &b->ops[i]; if (oi->kind == ALU_NONE) continue; size_t R = b->alpha[oi->alpha_id].alpha_len, cy = 0, cn = 0; if (R < SH_TWO) continue;
        for (size_t a = 0; a < R && a < SH_SIXTEEN; a++) for (size_t c = a + 1; c < R && c < SH_SIXTEEN; c++) { size_t r1 = sh_eval_any_op(b, i, a, c), r2 = sh_eval_any_op(b, i, c, a); if (r1 != NONE && r2 != NONE) { if (r1 == r2) cy++; else cn++; } }
        WiggleSig ws = {.comm_tested = (cy + cn) > 0, .is_commutative = cy > 0 && !cn}; if (cn) ws.non_abelian = true, ws.n_commutators += cn, sep++;
        for (size_t j = i + 1; j < b->n_ops; j++) if (b->ops[j].alpha_id == oi->alpha_id && b->ops[j].kind != ALU_NONE) {
            bool hit = false;
            for (size_t x = 0; x < R && x < SH_EIGHT && !hit; x++) for (size_t y = 0; y < R && y < SH_EIGHT && !hit; y++) {
                size_t f = sh_eval_any_op(b, i, x, y), g = sh_eval_any_op(b, j, x, y); if (f == NONE || g == NONE) continue;
                size_t gf = sh_eval_any_op(b, j, f, y), fg = sh_eval_any_op(b, i, g, y); if (gf != NONE && fg != NONE && gf != fg) ws.non_abelian = true, ws.n_commutators++, sep++, hit = true; } }
        if (oi->canon_id != NONE && oi->canon_id < b->n_canon) {
            CanonLaw *cl = &b->canon[oi->canon_id]; if (ws.comm_tested) cl->wiggle.comm_tested = true;
            cl->wiggle.is_commutative = cl->wiggle.comm_tested && !ws.non_abelian && cl->wiggle.is_commutative; if (ws.non_abelian) cl->wiggle.non_abelian = true; cl->wiggle.n_commutators += ws.n_commutators; } }
    se->tel.wiggles_separated += sep; }
static ShapeKind sk_of(AluKind ak) {
    if (ak == ALU_ADD || ak == ALU_SUB || ak == ALU_AFFINE) return SHAPE_RING_LINEAR;
    if (ak == ALU_MUL || ak == ALU_DIV || ak == ALU_MOD) return SHAPE_RING_MUL;
    return ak == ALU_XOR ? SHAPE_BITPLANE : (ak == ALU_ACTION ? SHAPE_CAYLEY_PERM : SHAPE_NONE); }
typedef struct { size_t a, b, c, oi; AluKind ak; } CspEq;
typedef struct { const CspEq *eq; size_t n_eq, S, R, nodes, lim; const size_t *ord, *ref_tbl; bool is_cayley; } CspCtx;
static bool csp_prop(const CspCtx *cx, size_t *pi, bool *used) {
    for (bool ch = true; ch;) {
        ch = false;
        for (size_t i = 0; i < cx->n_eq; i++) {
            CspEq e = cx->eq[i]; size_t ka = pi[e.a] != NONE ? 1 : 0, kb = pi[e.b] != NONE ? 1 : 0, kc = pi[e.c] != NONE ? 1 : 0, k = ka + kb + kc; if (k < SH_TWO) continue;
            if (k == SH_THREE) { if ((cx->is_cayley ? cx->ref_tbl[pi[e.a] * cx->R + pi[e.b]] : (e.ak == ALU_SUB ? sh_bp_sub_mod(pi[e.a], pi[e.b], cx->R) : sh_bp_add_mod(pi[e.a], pi[e.b], cx->R))) != pi[e.c]) return false; continue; }
            size_t tg = !kc ? e.c : (!kb ? e.b : e.a), v = NONE;
            if (!cx->is_cayley) v = !kc ? (e.ak == ALU_SUB ? sh_bp_sub_mod(pi[e.a], pi[e.b], cx->R) : sh_bp_add_mod(pi[e.a], pi[e.b], cx->R)) : (!kb ? (e.ak == ALU_SUB ? sh_bp_sub_mod(pi[e.a], pi[e.c], cx->R) : sh_bp_sub_mod(pi[e.c], pi[e.a], cx->R)) : (e.ak == ALU_SUB ? sh_bp_add_mod(pi[e.c], pi[e.b], cx->R) : sh_bp_sub_mod(pi[e.c], pi[e.b], cx->R)));
            else if (!kc) v = cx->ref_tbl[pi[e.a] * cx->R + pi[e.b]];
            else { size_t cnt = 0; for (size_t x = 0; x < cx->R; x++) if ((!kb ? cx->ref_tbl[pi[e.a] * cx->R + x] : cx->ref_tbl[x * cx->R + pi[e.b]]) == pi[e.c]) v = x, cnt++; if (cnt != 1) return cnt > 1; }
            if (v >= cx->R || used[v]) return false; pi[tg] = v, used[v] = true, ch = true; } }
    return true; }
static bool csp_dfs(CspCtx *cx, size_t *pi, bool *used) {
    if (!csp_prop(cx, pi, used) || ++cx->nodes > cx->lim) return false;
    size_t pick = NONE, p_sv[SH_SIXTEEN << 1]; bool u_sv[SH_SIXTEEN << 1]; for (size_t i = 0; i < cx->S && pick == NONE; i++) if (pi[cx->ord[i]] == NONE) pick = cx->ord[i];
    if (pick == NONE) return true;
    for (size_t v = 0; v < cx->R; v++) if (!used[v]) {
        memcpy(p_sv, pi, cx->S * sizeof *pi), memcpy(u_sv, used, cx->R * sizeof *used), p_sv[pick] = v, u_sv[v] = true;
        if (csp_dfs(cx, p_sv, u_sv)) { memcpy(pi, p_sv, cx->S * sizeof *pi), memcpy(used, u_sv, cx->R * sizeof *used); return true; }
        if (cx->nodes > cx->lim) return false; }
    return false; }
static bool cayley_iso(const size_t *t1, const size_t *t2, size_t R, size_t *pi_out) {
    if (!t1 || !t2 || R < SH_TWO || R > SH_SIXTEEN) return false;
    CspEq eqs[SH_SIXTEEN * SH_SIXTEEN]; size_t ne = 0, ord[SH_SIXTEEN], pi[SH_SIXTEEN]; bool used[SH_SIXTEEN] = {0};
    for (size_t i = 0; i < R; i++) { ord[i] = i, pi[i] = NONE; for (size_t j = 0; j < R; j++) if (t1[i * R + j] < R) eqs[ne++] = (CspEq){i, j, t1[i * R + j], 0, ALU_ACTION}; }
    size_t e1 = sh_table_identity(t1, R), e2 = sh_table_identity(t2, R); if (e1 != NONE && e2 != NONE) pi[e1] = e2, used[e2] = true;
    CspCtx cx = {.eq = eqs, .n_eq = ne, .S = R, .R = R, .nodes = 0, .lim = SH_BYTE << SH_FOUR, .ord = ord, .ref_tbl = t2, .is_cayley = true};
    if (!csp_dfs(&cx, pi, used)) return false; memcpy(pi_out, pi, R * sizeof *pi); return true; }
size_t sh_canon_register_or_merge(ShapeEngine *se, size_t op_id) {
    ShapeBody *b = se->body; CodecOpMap *op = &b->ops[op_id]; const AlphaChart *ac = &b->alpha[op->alpha_id]; ShapeKind sk = sk_of(op->kind);
    if (sk == SHAPE_NONE) return NONE;
    bool sig = ac->turn_sym != NONE, has_other = false; size_t eff_b = op->mod_m ? op->mod_m : ac->alpha_len;
    for (size_t ci = 0; ci < b->n_canon && !has_other; ci++) {
        const CanonLaw *cl = &b->canon[ci]; size_t cl_b = cl->mod_m ? cl->mod_m : cl->base;
        if (cl->kind != sk || cl->alu_kind != op->kind || cl_b != eff_b || cl->mod_m != op->mod_m || (cl->turn_sym != NONE) != sig) continue;
        for (size_t q = 0; q < b->n_ops && !has_other; q++) if (q != op_id && b->ops[q].canon_id == ci && b->ops[q].codec_id != op->codec_id) has_other = true;
    }
    if (has_other) se->tel.n_equiv_probes++;
    for (size_t ci = 0; ci < b->n_canon; ci++) {
        CanonLaw *cl = &b->canon[ci]; size_t cl_b = cl->mod_m ? cl->mod_m : cl->base;
        if (cl->kind != sk || cl->alu_kind != op->kind || cl_b != eff_b || cl->mod_m != op->mod_m || (cl->turn_sym != NONE) != sig) continue;
        const AlphaChart *ca = &b->alpha[cl->alpha_id]; size_t R = eff_b, pi[SH_SIXTEEN] = {0}; bool exact = (ca->alpha_len >= R && ac->alpha_len >= R), use_pi = false;
        if (exact && op->kind == ALU_ACTION && op->act_ok) {
            size_t ref = NONE; for (size_t q = 0; q < b->n_ops; q++) if (q != op_id && b->ops[q].canon_id == ci && b->ops[q].act_ok) { ref = q; break; }
            exact = (ref != NONE);
            for (size_t x = 0; x < R && exact; x++) for (size_t y = 0; y < R && exact; y++) {
                size_t rx = sh_eval_any_op(b, op_id, ac->val[x], ac->val[y]), rr = sh_eval_any_op(b, ref, ac->val[x], ac->val[y]);
                if (rx == NONE || rx != rr) exact = false; }
            if (!exact && ref != NONE && op->tbl && b->ops[ref].tbl && op->tbl_r == R && b->ops[ref].tbl_r == R && cayley_iso(op->tbl, b->ops[ref].tbl, R, pi)) exact = use_pi = true;
        }
        if (!exact) continue;
        op->canon_id = ci, op->pi_len = R; free(op->pi_to_canon), free(op->pi_from_canon);
        op->pi_to_canon = nought(R, sizeof *op->pi_to_canon), op->pi_from_canon = nought(R, sizeof *op->pi_from_canon);
        for (size_t v = 0; v < R; v++) op->pi_to_canon[v] = ca->inv[use_pi ? pi[v] : v], op->pi_from_canon[v] = ac->inv[v];
        cl->support += op->support; if (ac->has_carry_cocycle) cl->has_carry_cocycle = true;
        if (has_other) {
            se->tel.n_merged_pairs++; se->tel.shape_id_match_q16 = (size_t)(((FieldWide)se->tel.n_merged_pairs << HOLD_FRACTION) / se->tel.n_equiv_probes);
            if (se->h) resonance_record_deposit(se->h, MILL_L0_SHAPE); }
        return ci; }
    if (has_other && se->tel.n_equiv_probes) se->tel.shape_id_match_q16 = (size_t)(((FieldWide)se->tel.n_merged_pairs << HOLD_FRACTION) / se->tel.n_equiv_probes);
    b->canon = room_for(b->canon, &b->canon_cap, b->n_canon + 1, sizeof *b->canon); size_t cid = b->n_canon++;
    if (se->h) resonance_record_deposit(se->h, MILL_L0_SHAPE);
    b->canon[cid] = (CanonLaw){.canon_id = cid, .kind = sk, .alu_kind = op->kind, .alpha_id = op->alpha_id, .base = ac->alpha_len,
                               .mod_m = op->mod_m, .turn_sym = ac->turn_sym, .has_carry_cocycle = ac->has_carry_cocycle, .is_echo = op->is_echo, .support = op->support,
                               .wiggle = {.comm_tested = true, .is_commutative = (op->kind == ALU_ADD || op->kind == ALU_MUL || op->kind == ALU_XOR)}};
    op->canon_id = cid, se->tel.n_canon_laws = b->n_canon; return cid; }
static bool partial_latin_ok(const size_t *tbl, size_t S, size_t R) {
    if (R > (SH_SIXTEEN << 1)) return false;
    for (size_t i = 0; i < S; i++) {
        bool rs[SH_SIXTEEN << 1] = {0}, cs[SH_SIXTEEN << 1] = {0};
        for (size_t j = 0; j < S; j++) { size_t rv = tbl[i * S + j], cv = tbl[j * S + i]; if (rv != NONE) { if (rv >= S || rs[rv]) return false; rs[rv] = true; } if (cv != NONE) { if (cv >= S || cs[cv]) return false; cs[cv] = true; } } }
    return true; }
static size_t register_partial_alpha(ShapeBody *b, size_t R, size_t S, const size_t *asym, const size_t *pi, size_t K, size_t turn_sym, bool has_carry, const Rings *rings) {
    b->alpha = room_for(b->alpha, &b->alpha_cap, b->n_alpha + 1, sizeof *b->alpha); size_t aid = b->n_alpha++; AlphaChart *ac = &b->alpha[aid];
    *ac = (AlphaChart){.alpha_len = R, .sym = nought(R, sizeof *ac->sym), .val = nought(R, sizeof *ac->val), .inv = nought(R, sizeof *ac->inv), .sym_to_val = nought(K, sizeof *ac->sym_to_val), .sym_to_idx = nought(K, sizeof *ac->sym_to_idx), .id_idx = NONE, .turn_sym = turn_sym, .carry_base = R, .max_digits = 1, .has_ring = true, .has_carry_cocycle = has_carry};
    for (size_t s = 0; s < K; s++) ac->sym_to_val[s] = ac->sym_to_idx[s] = NONE;
    for (size_t v = 0; v < R; v++) ac->sym[v] = ac->inv[v] = NONE, ac->val[v] = v;
    for (size_t d = 0; d < S; d++) { ac->sym[d] = asym[d], ac->val[d] = pi[d], ac->inv[pi[d]] = asym[d], ac->sym_to_val[asym[d]] = pi[d], ac->sym_to_idx[asym[d]] = d; if (!pi[d]) ac->id_idx = d; }
    if (rings) (void)sh_chart_seed_rings(ac, rings); return aid; }
static bool bind_bridge_op(ShapeEngine *se, size_t cid, const size_t *onm, size_t ol, size_t ci, size_t aid, size_t n_ex, bool set_pi) {
    ShapeBody *b = se->body; const CanonLaw *cl = &b->canon[ci]; const AlphaChart *ac = &b->alpha[aid], *ca = &b->alpha[cl->alpha_id];
    b->ops = room_for(b->ops, &b->ops_cap, b->n_ops + 1, sizeof *b->ops); CodecOpMap *op = &b->ops[b->n_ops++];
    *op = (CodecOpMap){.codec_id = cid, .op_name = sh_dup_words(onm, ol), .op_len = ol, .canon_id = ci, .alpha_id = aid, .mod_m = cl->mod_m, .kind = cl->alu_kind, .comp1 = NONE, .comp2 = NONE, .support = n_ex};
    if (set_pi && ac->alpha_len == ca->alpha_len) {
        size_t R = ac->alpha_len; op->pi_len = R, op->pi_to_canon = nought(R, sizeof *op->pi_to_canon), op->pi_from_canon = nought(R, sizeof *op->pi_from_canon);
        for (size_t v = 0; v < R; v++) op->pi_to_canon[v] = ca->inv[v], op->pi_from_canon[v] = ac->inv[v]; }
    b->canon[ci].support += n_ex, se->tel.n_equiv_probes++, se->tel.n_merged_pairs++;
    return se->tel.shape_id_match_q16 = (size_t)(((FieldWide)se->tel.n_merged_pairs << HOLD_FRACTION) / se->tel.n_equiv_probes), true; }
static bool try_bridge_csp(ShapeEngine *se, size_t cid, const size_t *onm, size_t ol, const CallForest *const *fs, const size_t *const *bufs, size_t n_ex) {
    ShapeBody *b = se->body; size_t K = se->kinds ? se->kinds : SH_BYTE, lim = K < SH_BYTE ? K : SH_BYTE, max_eq = SH_BYTE >> SH_TWO; if (n_ex < SH_TWO || cid >= b->bc.n_codecs) return false;
    size_t a0[SH_SIXTEEN << 1], d0[SH_SIXTEEN << 1] = {0}, s20[SH_BYTE], S0 = 0, ne0 = 0, sib_ln[SH_EIGHT] = {0}, n_sib = 0;
    const size_t *sib_nm[SH_EIGHT] = {0}; CspEq eq0[SH_BYTE >> SH_TWO]; for (size_t s = 0; s < SH_BYTE; s++) s20[s] = NONE;
    for (size_t i = 0; i < n_ex && ne0 < max_eq; i++) {
        const CallFrame *rf = &fs[i]->frame[fs[i]->root]; const size_t *bf = bufs[i]; if (rf->n_args != SH_TWO || !rf->n_outs) return false;
        size_t sy[SH_THREE] = {bf[rf->args[0].off], bf[rf->args[1].off], bf[rf->outs[0].off]}, ix[SH_THREE];
        for (size_t q = 0; q < SH_THREE; q++) { if (sy[q] >= lim) return false; if (s20[sy[q]] == NONE) { if (S0 >= (SH_SIXTEEN << 1)) return false; s20[sy[q]] = S0, a0[S0++] = sy[q]; } ix[q] = s20[sy[q]], d0[ix[q]]++; }
        eq0[ne0++] = (CspEq){ix[0], ix[1], ix[SH_TWO], 0, ALU_NONE}; }
    bool all_known = false;
    for (size_t ai = 0; ai < b->n_alpha && !all_known; ai++) if (b->alpha[ai].has_ring) {
        bool ok = true; for (size_t d = 0; d < S0 && ok; d++) if (b->alpha[ai].sym_to_val[a0[d]] == NONE) ok = false; if (ok) all_known = true; }
    if (all_known && n_ex > SH_EIGHT) return false;
    for (size_t i = 0; i < b->n_calls && n_sib < SH_EIGHT; i++) {
        const RawCallRec *rc = &b->calls[i]; CallForest cf; if (!boundary_codec_parse_fixity(&b->bc, rc->prev_bytes, rc->prev_len, rc->bytes, rc->len, cid, &cf) || cf.root == NONE) continue;
        const CallFrame *rf = &cf.frame[cf.root]; const size_t *eb = b->bc.codec[cid].has_paired_line ? rc->prev_bytes : rc->bytes;
        if (rf->n_args != SH_TWO || !rf->n_outs || rf->args[0].len != 1 || rf->args[1].len != 1 || rf->outs[0].len != 1) continue;
        const size_t *cn = eb + rf->op.off; size_t cln = rf->op.len; if (sh_span_eq(cn, cln, onm, ol)) continue;
        bool dup = false; for (size_t q = 0; q < n_sib && !dup; q++) dup = sh_span_eq(cn, cln, sib_nm[q], sib_ln[q]);
        if (!dup) sib_nm[n_sib] = cn, sib_ln[n_sib++] = cln; }
    for (size_t si = 0; si <= n_sib; si++) {
        size_t asym[SH_SIXTEEN << 1], deg[SH_SIXTEEN << 1], s2i[SH_BYTE], S = S0, n_eq = ne0, tbl[SH_BYTE * SH_FOUR], ord[SH_SIXTEEN << 1]; CspEq eqs[SH_BYTE >> SH_TWO];
        memcpy(asym, a0, S0 * sizeof *a0), memcpy(deg, d0, sizeof d0), memcpy(s2i, s20, sizeof s20), memcpy(eqs, eq0, ne0 * sizeof *eq0);
        if (si < n_sib) for (size_t i = 0; i < b->n_calls && n_eq < max_eq; i++) {
            const RawCallRec *rc = &b->calls[i]; CallForest cf; if (!boundary_codec_parse_fixity(&b->bc, rc->prev_bytes, rc->prev_len, rc->bytes, rc->len, cid, &cf) || cf.root == NONE) continue;
            const CallFrame *rf = &cf.frame[cf.root]; const size_t *eb = b->bc.codec[cid].has_paired_line ? rc->prev_bytes : rc->bytes;
            if (rf->n_args != SH_TWO || !rf->n_outs || rf->args[0].len != 1 || rf->args[1].len != 1 || rf->outs[0].len != 1 || !sh_span_eq(eb + rf->op.off, rf->op.len, sib_nm[si], sib_ln[si])) continue;
            size_t sy[SH_THREE] = {eb[rf->args[0].off], eb[rf->args[1].off], rc->bytes[rf->outs[0].off]}, ix[SH_THREE]; bool bad = false;
            for (size_t q = 0; q < SH_THREE && !bad; q++) if (sy[q] >= lim || (s2i[sy[q]] == NONE && S >= (SH_SIXTEEN << 1))) bad = true; if (bad) continue;
            for (size_t q = 0; q < SH_THREE; q++) { if (s2i[sy[q]] == NONE) s2i[sy[q]] = S, asym[S++] = sy[q]; ix[q] = s2i[sy[q]], deg[ix[q]]++; }
            eqs[n_eq++] = (CspEq){ix[0], ix[1], ix[SH_TWO], 1, ALU_NONE}; }
        if (S > (SH_SIXTEEN << 1)) continue;
        for (size_t q = 0; q < S * S; q++) tbl[q] = NONE;
        bool tbad = false; for (size_t i = 0; i < n_ex && !tbad; i++) { size_t p = eqs[i].a * S + eqs[i].b; if (tbl[p] != NONE && tbl[p] != eqs[i].c) tbad = true; tbl[p] = eqs[i].c; }
        if (tbad) continue;
        for (size_t i = 0; i < S; i++) ord[i] = i;
        for (size_t i = 1; i < S; i++) { size_t key = ord[i], j = i; while (j && deg[ord[j - 1]] < deg[key]) ord[j] = ord[j - 1], j--; ord[j] = key; }
        for (size_t ci = 0; ci < b->n_canon; ci++) {
            const CanonLaw *cl = &b->canon[ci]; size_t R = cl->mod_m ? cl->mod_m : cl->base, ref_op = NONE; bool is_cay = (cl->kind == SHAPE_CAYLEY_PERM);
            if ((cl->kind != SHAPE_RING_LINEAR && !is_cay) || (is_cay && si < n_sib)) continue;
            if (is_cay) { if (R > SH_SIXTEEN) continue; for (size_t q = 0; q < b->n_ops; q++) if (b->ops[q].canon_id == ci && b->ops[q].tbl && b->ops[q].tbl_r == R) { ref_op = q; break; } if (ref_op == NONE) continue; }
            else if (!cl->mod_m || cl->alu_kind == ALU_AFFINE) continue;
            if (R < SH_TWO || R > (SH_SIXTEEN << 1) || S > R || !partial_latin_ok(tbl, S, R)) continue;
            if (cl->wiggle.comm_tested && cl->wiggle.is_commutative) {
                bool ok = true; for (size_t a = 0; a < S && ok; a++) for (size_t c = a + 1; c < S && ok; c++) if (tbl[a * S + c] != NONE && tbl[c * S + a] != NONE && tbl[a * S + c] != tbl[c * S + a]) ok = false; if (!ok) continue; }
            size_t comp[SH_SIXTEEN * SH_SIXTEEN]; if (is_cay && S == R && R <= SH_SIXTEEN) { memcpy(comp, tbl, S * S * sizeof *tbl); if (!complete_group_tbl(comp, R)) continue; }
            AluKind k0 = cl->alu_kind, k1 = (k0 == ALU_ADD ? ALU_SUB : ALU_ADD); for (size_t i = 0; i < n_eq; i++) eqs[i].ak = eqs[i].oi ? k1 : k0;
            size_t pi[SH_SIXTEEN << 1], id = sh_table_identity(tbl, S), anchors = 0; bool used[SH_SIXTEEN << 1] = {0}, ok = true; for (size_t d = 0; d < S; d++) pi[d] = NONE;
            if (id != NONE) { size_t cv = is_cay ? sh_table_identity(b->ops[ref_op].tbl, R) : 0; if (cv < R && !used[cv]) pi[id] = cv, used[cv] = true, anchors++; }
            if (!is_cay) for (size_t i = 0; i < n_eq && ok && anchors < SH_EIGHT; i++) {
                CspEq e = eqs[i]; size_t z = e.a == e.c ? e.b : (e.ak == ALU_ADD && e.b == e.c ? e.a : (e.ak == ALU_SUB && e.a == e.b ? e.c : NONE));
                if (z != NONE) { if (pi[z] != NONE && pi[z] != 0) ok = false; else if (pi[z] == NONE) { if (used[0]) ok = false; else pi[z] = 0, used[0] = true, anchors++; } } }
            CspCtx cx = {.eq = eqs, .n_eq = n_eq, .S = S, .R = R, .nodes = 0, .lim = SH_BYTE << SH_FOUR, .ord = ord, .ref_tbl = is_cay ? b->ops[ref_op].tbl : NULL, .is_cayley = is_cay};
            if (!ok || !csp_dfs(&cx, pi, used)) continue;
            size_t aid = register_partial_alpha(b, R, S, asym, pi, K, NONE, false, se->rings); if (is_cay) b->alpha[aid].has_ring = false; else measure_ex_sq_defect(&se->tel, &b->alpha[aid], fs, bufs, n_ex, cl->mod_m);
            return bind_bridge_op(se, cid, onm, ol, ci, aid, n_ex, true); } }
    return false; }
static size_t codec_max_val(const ShapeBody *b, size_t cid, const AlphaChart *ac) {
    size_t mv = 0; if (!ac || !ac->sym_to_val || cid >= b->bc.n_codecs) return 0;
    for (size_t i = 0; i < b->n_calls; i++) {
        const RawCallRec *rc = &b->calls[i]; CallForest cf; if (!boundary_codec_parse_fixity(&b->bc, rc->prev_bytes, rc->prev_len, rc->bytes, rc->len, cid, &cf) || cf.root == NONE) continue;
        const CallFrame *rf = &cf.frame[cf.root]; const size_t *eb = b->bc.codec[cid].has_paired_line ? rc->prev_bytes : rc->bytes;
        if (rf->n_args != SH_TWO || !rf->n_outs || rf->args[0].len != 1 || rf->args[1].len != 1 || rf->outs[0].len != 1) continue;
        size_t sy[SH_THREE] = {eb[rf->args[0].off], eb[rf->args[1].off], rc->bytes[rf->outs[0].off]};
        for (size_t q = 0; q < SH_THREE; q++) if (sy[q] < SH_BYTE && ac->sym_to_val[sy[q]] != NONE && ac->sym_to_val[sy[q]] > mv) mv = ac->sym_to_val[sy[q]]; }
    return mv; }
bool sh_try_bridge_transfer(ShapeEngine *se, size_t cid, const size_t *onm, size_t ol, const CallForest *const *fs, const size_t *const *bufs, size_t n_ex) {
    ShapeBody *b = se->body; if (!n_ex || !b->n_canon) return false; bool single_d = true;
    for (size_t i = 0; i < n_ex && single_d; i++) { const CallFrame *rf = &fs[i]->frame[fs[i]->root]; if (rf->args[0].len != 1 || rf->args[1].len != 1 || rf->outs[0].len != 1) single_d = false; }
    for (size_t pass = 0; pass < SH_TWO; pass++) {
        size_t bci = NONE, bm = 0, bsup = 0; bool bok = false;
        for (size_t ci = 0; ci < b->n_canon; ci++) {
            const CanonLaw *cl = &b->canon[ci]; if (cl->kind != SHAPE_RING_LINEAR || (single_d && !pass && !cl->mod_m) || (pass && cl->mod_m)) continue;
            const AlphaChart *ac = &b->alpha[cl->alpha_id];
            if (!(cl->mod_m ? sh_verify_mod_ex(ac, fs, bufs, n_ex, cl->alu_kind == ALU_SUB, cl->mod_m) : verify_pos_ex(ac, fs, bufs, n_ex, cl->alu_kind == ALU_SUB, NULL, NULL))) continue;
            size_t em = cl->mod_m ? cl->mod_m : cl->base; bool fit = !cl->mod_m || codec_max_val(b, cid, ac) < cl->mod_m;
            if (bci == NONE || (fit && !bok) || (fit == bok && (em > bm || (em == bm && cl->support > bsup)))) bci = ci, bm = em, bsup = cl->support, bok = fit; }
        if (bci != NONE) { measure_ex_sq_defect(&se->tel, &b->alpha[b->canon[bci].alpha_id], fs, bufs, n_ex, b->canon[bci].mod_m); return bind_bridge_op(se, cid, onm, ol, bci, b->canon[bci].alpha_id, n_ex, false); } }
    size_t bci = NONE, bai = NONE, bm = 0, bsup = 0;
    for (size_t ci = 0; ci < b->n_canon; ci++) {
        const CanonLaw *cl = &b->canon[ci]; if (cl->kind != SHAPE_RING_LINEAR || !cl->mod_m) continue;
        for (size_t ai = 0; ai < b->n_alpha; ai++) if (ai != cl->alpha_id && b->alpha[ai].has_ring && b->alpha[ai].alpha_len == cl->mod_m && sh_verify_mod_ex(&b->alpha[ai], fs, bufs, n_ex, cl->alu_kind == ALU_SUB, cl->mod_m))
            if (bci == NONE || cl->mod_m > bm || (cl->mod_m == bm && cl->support > bsup)) bci = ci, bai = ai, bm = cl->mod_m, bsup = cl->support; }
    if (bci != NONE) { measure_ex_sq_defect(&se->tel, &b->alpha[bai], fs, bufs, n_ex, b->canon[bci].mod_m); return bind_bridge_op(se, cid, onm, ol, bci, bai, n_ex, true); }
    return single_d && try_bridge_csp(se, cid, onm, ol, fs, bufs, n_ex); }
