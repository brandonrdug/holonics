/* codec.c: Zero-ASCII PortCodec, multi-codec BoundaryCodec, CutSR, and phi_fix canonicalizer.
 * Zero floats, zero signed types, zero fixed-width words, zero bare literals > 1, zero unary dials. */
#include "athena/codec.h"
#include "hold/hold.h"
#include <limits.h>
#include <stdlib.h>
#include <string.h>

enum : size_t {
    C_TWO = 1 << 1, C_THREE = C_TWO | 1, C_FOUR = C_TWO << 1, C_FIVE = C_FOUR | 1, C_EIGHT = CHAR_BIT, C_SIXTEEN = C_EIGHT << 1, C_BYTE = UCHAR_MAX + 1,
    CODEC_SENSORY_MIN_RUN = SPAN_PLACES, CODEC_BIN_WIN = SPAN_PLACES, CODEC_BIN_MIN_LEN = CHAR_BIT };

static bool has_two_distinct(const unsigned char *buf, size_t len) {
    if (len < C_TWO) return false; size_t f = (size_t)buf[0];
    for (size_t i = 1; i < len; i++) if ((size_t)buf[i] != f) return true; return false;
}
static size_t entropy_q16_words(const size_t *buf, size_t len) {
    if (len < C_TWO) return 0;
    size_t cnt[C_BYTE] = {0}, extra = 0, lt = hold_lg(len);
    for (size_t i = 0; i < len; i++) { if (buf[i] < C_BYTE) cnt[buf[i]]++; else extra++; }
    unsigned __int128 s = extra ? (unsigned __int128)extra * (lt - hold_lg(extra)) : 0; for (size_t b = 0; b < C_BYTE; b++) if (cnt[b]) s += (unsigned __int128)cnt[b] * (lt - hold_lg(cnt[b]));
    return (size_t)(s / len); }
static size_t entropy_q16_bytes(const unsigned char *buf, size_t len) {
    if (len < C_TWO) return 0;
    size_t cnt[C_BYTE] = {0}, lt = hold_lg(len);
    for (size_t i = 0; i < len; i++) cnt[(size_t)buf[i]]++; unsigned __int128 s = 0;
    for (size_t b = 0; b < C_BYTE; b++) if (cnt[b]) s += (unsigned __int128)cnt[b] * (lt - hold_lg(cnt[b])); return (size_t)(s / len);
}
static void push_span(PortCodecSpans *out, size_t start, size_t len, CodecKind kind) {
    if (!len) return;
    if (kind == CODEC_SENSORY) out->sensory_bytes += len;
    else if (kind == CODEC_BINARY) out->binary_bytes += len;
    else out->symbolic_bytes += len;
    if (out->n && out->span[out->n - 1].kind == kind && out->span[out->n - 1].start + out->span[out->n - 1].len == start) { out->span[out->n - 1].len += len; return; }
    out->span = room_for(out->span, &out->cap, out->n + 1, sizeof *out->span);
    out->span[out->n++] = (CodecSpan){.start = start, .len = len, .kind = kind};
}
void port_codec_spans_free(PortCodecSpans *cs) { if (cs) { free(cs->span); *cs = (PortCodecSpans){0}; } }

typedef struct { size_t h1_q16, uniq, mode_cnt, adj_same; } WinStats;
static WinStats window_stats(const unsigned char *buf, size_t len) {
    WinStats st = {0}; if (!len) return st;
    size_t cnt[C_BYTE] = {0}, lt = hold_lg(len);
    for (size_t i = 0; i < len; i++) { cnt[(size_t)buf[i]]++; if (i && (size_t)buf[i] == (size_t)buf[i - 1]) st.adj_same++; }
    unsigned __int128 s = 0;
    for (size_t b = 0; b < C_BYTE; b++) if (cnt[b]) { st.uniq++; if (cnt[b] > st.mode_cnt) st.mode_cnt = cnt[b]; s += (unsigned __int128)cnt[b] * (lt - hold_lg(cnt[b])); }
    return st.h1_q16 = len > 1 ? (size_t)(s / len) : 0, st; }
static size_t mdl_cost_q16(size_t c, size_t tot, size_t uniq) {
    size_t base = hold_lg(tot + uniq); if (c) return base - hold_lg(c);
    size_t esc = C_BYTE > uniq ? hold_lg(C_BYTE - uniq) : 0, lu = uniq ? hold_lg(uniq) : 0; return base + (esc > lu ? esc - lu : 0); }
static size_t hist_uniq(const size_t cnt[C_BYTE], size_t *tot_out) {
    size_t u = 0, t = 0; for (size_t b = 0; b < C_BYTE; b++) if (cnt[b]) u++, t += cnt[b]; return *tot_out = t, u; }
static bool win_is_dense_binary(WinStats st, size_t len) {
    size_t h475 = (C_FOUR << HOLD_FRACTION) + ((C_THREE << HOLD_FRACTION) >> C_TWO); return len >= CODEC_BIN_MIN_LEN && st.h1_q16 >= h475 && (st.uniq << 1) >= len; }
static bool win_is_sparse_pad(WinStats st, size_t len) { return len >= CODEC_BIN_MIN_LEN && (st.mode_cnt << 1) >= len && (st.adj_same << C_TWO) >= len; }
static bool win_is_clean_symbolic(WinStats st, size_t len) {
    size_t h475 = (C_FOUR << HOLD_FRACTION) + ((C_THREE << HOLD_FRACTION) >> C_TWO); return len >= CODEC_BIN_WIN && st.h1_q16 < h475 && (st.uniq << 1) < len && (st.adj_same << 1) < len && !win_is_sparse_pad(st, len); }
static size_t mdl_cut_edge(const unsigned char *buf, size_t lo, size_t hi, const size_t cl[C_BYTE], const size_t cr[C_BYTE], bool prefer_left) {
    size_t n = hi - lo, best = 0, cur = 0; for (size_t k = 0; k < n; k++) cur += cr[(size_t)buf[lo + k]];
    size_t best_c = cur;
    for (size_t k = 1; k <= n; k++) { size_t x = (size_t)buf[lo + k - 1]; cur = cur + cl[x] - cr[x]; if (cur < best_c || (!prefer_left && cur == best_c)) best_c = cur, best = k; }
    return lo + best; }
static void mv_bin(PortCodecSpans *out, size_t bi, size_t si, size_t mv, bool grow, bool left) {
    if (grow) { out->span[bi].len += mv, out->span[si].len -= mv, out->symbolic_bytes -= mv, out->binary_bytes += mv; if (left) out->span[bi].start -= mv; else out->span[si].start += mv; }
    else { out->span[bi].len -= mv, out->span[si].len += mv, out->symbolic_bytes += mv, out->binary_bytes -= mv; if (left) out->span[bi].start += mv; else out->span[si].start -= mv; } }
static void refine_bin_edges(const unsigned char *buf, size_t g0, size_t g1, PortCodecSpans *out, size_t from) {
    size_t sym_cnt[C_BYTE] = {0}, sym_all[C_BYTE] = {0}, sym_tot = 0, sym_uniq, cs[C_BYTE], cb[C_BYTE];
    for (size_t i = from; i < out->n; i++) if (out->span[i].kind == CODEC_SYMBOLIC) {
        size_t s0 = out->span[i].start, s1 = s0 + out->span[i].len; for (size_t p = s0; p < s1; p++) sym_all[(size_t)buf[p]]++;
        size_t c0 = (i > from && out->span[i - 1].kind == CODEC_BINARY) ? (s0 + CODEC_BIN_WIN) : s0;
        size_t c1 = (i + 1 < out->n && out->span[i + 1].kind == CODEC_BINARY) ? (s1 > CODEC_BIN_WIN ? s1 - CODEC_BIN_WIN : 0) : s1;
        for (size_t p = c0; p < c1; p++) sym_cnt[(size_t)buf[p]]++; }
    sym_uniq = hist_uniq(sym_cnt, &sym_tot); if (!sym_tot) sym_uniq = hist_uniq(sym_all, &sym_tot), memcpy(sym_cnt, sym_all, sizeof sym_cnt); if (!sym_tot) return;
    for (size_t b = 0; b < C_BYTE; b++) cs[b] = mdl_cost_q16(sym_cnt[b], sym_tot, sym_uniq);
    for (size_t i = from; i < out->n; i++) if (out->span[i].kind == CODEC_BINARY) {
        size_t bs = out->span[i].start, be = bs + out->span[i].len, bin_cnt[C_BYTE] = {0}, bin_tot = 0;
        size_t b0 = (be - bs > (CODEC_BIN_WIN << 1)) ? bs + CODEC_BIN_WIN : bs, b1 = (be - bs > (CODEC_BIN_WIN << 1)) ? be - CODEC_BIN_WIN : be;
        for (size_t p = b0; p < b1; p++) bin_cnt[(size_t)buf[p]]++;
        size_t bin_uniq = hist_uniq(bin_cnt, &bin_tot); if (!bin_tot) continue;
        for (size_t b = 0; b < C_BYTE; b++) cb[b] = mdl_cost_q16(bin_cnt[b], bin_tot, bin_uniq);
        if (i > from && out->span[i - 1].kind == CODEC_SYMBOLIC && out->span[i - 1].len) {
            size_t lim_l = bs > g0 + CODEC_BIN_WIN ? bs - CODEC_BIN_WIN : g0, lo = out->span[i - 1].start > lim_l ? out->span[i - 1].start : lim_l, hi = bs + CODEC_BIN_WIN < be ? bs + CODEC_BIN_WIN : be;
            size_t nbs = mdl_cut_edge(buf, lo, hi, cs, cb, true);
            if (nbs < bs) mv_bin(out, i, i - 1, bs - nbs, true, true), bs = nbs; else if (nbs > bs && nbs < be) mv_bin(out, i, i - 1, nbs - bs, false, true), bs = nbs; }
        if (i + 1 < out->n && out->span[i + 1].kind == CODEC_SYMBOLIC && out->span[i + 1].len) {
            size_t lim_r = be + CODEC_BIN_WIN < g1 ? be + CODEC_BIN_WIN : g1, hi = out->span[i + 1].start + out->span[i + 1].len < lim_r ? out->span[i + 1].start + out->span[i + 1].len : lim_r;
            size_t lo = be > bs + CODEC_BIN_WIN ? be - CODEC_BIN_WIN : bs, nbe = mdl_cut_edge(buf, lo, hi, cb, cs, false);
            if (nbe > be) mv_bin(out, i, i + 1, nbe - be, true, false); else if (nbe < be && nbe > bs) mv_bin(out, i, i + 1, be - nbe, false, false); } }
    size_t w = from;
    for (size_t i = from; i < out->n; i++) {
        if (!out->span[i].len) continue;
        if (w > from && out->span[w - 1].kind == out->span[i].kind && out->span[w - 1].start + out->span[w - 1].len == out->span[i].start) out->span[w - 1].len += out->span[i].len;
        else out->span[w++] = out->span[i]; }
    out->n = w; }
static void emit_non_sensory_gap(const unsigned char *buf, size_t g0, size_t g1, PortCodecSpans *out) {
    if (g1 <= g0) return;
    size_t nw = (g1 - g0 + CODEC_BIN_WIN - 1) / CODEC_BIN_WIN, from = out->n, *cls = nought(nw, sizeof *cls);
    for (size_t w = 0; w < nw; w++) {
        size_t pos = g0 + w * CODEC_BIN_WIN, wl = g1 - pos < CODEC_BIN_WIN ? g1 - pos : CODEC_BIN_WIN; WinStats st = window_stats(buf + pos, wl);
        cls[w] = win_is_dense_binary(st, wl) ? C_TWO : (win_is_sparse_pad(st, wl) ? 1 : 0); }
    for (size_t w = 1; w < nw; w++) if (cls[w] == 1 && cls[w - 1] == 1) cls[w - 1] = cls[w] = C_TWO;
    for (size_t w = nw; w-- > 1; ) if (cls[w] == C_TWO && cls[w - 1] == 1) cls[w - 1] = C_TWO;
    for (size_t w = 1; w < nw; w++) if (cls[w - 1] == C_TWO && cls[w] == 1) cls[w] = C_TWO;
    bool in_bin = false;
    for (size_t w = 0; w < nw; w++) {
        size_t pos = g0 + w * CODEC_BIN_WIN, wl = g1 - pos < CODEC_BIN_WIN ? g1 - pos : CODEC_BIN_WIN;
        if (in_bin) { if (win_is_clean_symbolic(window_stats(buf + pos, wl), wl)) in_bin = false, push_span(out, pos, wl, CODEC_SYMBOLIC); else push_span(out, pos, wl, CODEC_BINARY); }
        else if (cls[w] == C_TWO) in_bin = true, push_span(out, pos, wl, CODEC_BINARY); else push_span(out, pos, wl, CODEC_SYMBOLIC); }
    free(cls), refine_bin_edges(buf, g0, g1, out, from); }
static size_t discover_sensory_frame_end(const unsigned char *buf, size_t bulk, const PortCodecConfig *cfg) {
    size_t hits[C_BYTE] = {0}, i = 0, runs = 0;
    while (i < bulk) {
        if (!port_codec_is_sensory_byte((size_t)buf[i], cfg)) { i++; continue; }
        size_t rs = i; while (i < bulk && port_codec_is_sensory_byte((size_t)buf[i], cfg)) i++;
        if (i - rs < CODEC_SENSORY_MIN_RUN || !has_two_distinct(buf + rs, i - rs)) continue; runs++;
        if (i < bulk && !port_codec_is_sensory_byte((size_t)buf[i], cfg)) {
            hits[(size_t)buf[i]] += C_TWO; if (i + 1 < bulk && !port_codec_is_sensory_byte((size_t)buf[i + 1], cfg)) hits[(size_t)buf[i + 1]]++;
        }
    }
    if (!runs) return NONE; size_t best = NONE, bc = 0;
    for (size_t b = 0; b < C_BYTE; b++) if (hits[b] > bc) best = b, bc = hits[b]; return (runs == 1 && best != NONE && bc < C_TWO) ? NONE : best;
}
void port_codec_segment_tower(const unsigned char *buf, size_t bulk, const PortCodecConfig *cfg,
                              const PlanesTowerReport *tower, PortCodecSpans *out) {
    if (!out) return;
    *out = (PortCodecSpans){0};
    if (!buf || !bulk) return;
    if (!cfg || !cfg->sight || !cfg->kinds) emit_non_sensory_gap(buf, 0, bulk, out);
    else {
        size_t fe = discover_sensory_frame_end(buf, bulk, cfg), gap = 0, i = 0;
        while (i < bulk) {
            if (!port_codec_is_sensory_byte((size_t)buf[i], cfg)) { i++; continue; }
            size_t rs = i; while (i < bulk && port_codec_is_sensory_byte((size_t)buf[i], cfg)) i++;
            size_t re = i; if (re - rs < CODEC_SENSORY_MIN_RUN || !has_two_distinct(buf + rs, re - rs)) continue;
            bool lok = !rs || (fe != NONE && (size_t)buf[rs - 1] == fe) || (!port_codec_is_sensory_byte((size_t)buf[rs - 1], cfg) && (rs == 1 || (fe != NONE && (size_t)buf[rs - C_TWO] == fe)));
            bool rok = re == bulk || (fe != NONE && (size_t)buf[re] == fe) || (re + 1 < bulk && fe != NONE && (size_t)buf[re + 1] == fe) || (rs && re < bulk && (size_t)buf[re] == (size_t)buf[rs - 1]);
            if (!lok && !rok) continue; size_t fs = rs, f_e = re;
            if (rs > gap && !port_codec_is_sensory_byte((size_t)buf[rs - 1], cfg) && (fe == NONE || (size_t)buf[rs - 1] != fe) && (rs == 1 || (fe != NONE && (size_t)buf[rs - C_TWO] == fe))) fs = rs - 1;
            if (f_e + 1 < bulk && !port_codec_is_sensory_byte((size_t)buf[f_e], cfg) && fe != NONE && (size_t)buf[f_e] != fe && (size_t)buf[f_e + 1] == fe) f_e++;
            if (f_e < bulk && fe != NONE && (size_t)buf[f_e] == fe) f_e++;
            if (fs > gap) emit_non_sensory_gap(buf, gap, fs, out); push_span(out, fs, f_e - fs, CODEC_SENSORY); i = gap = f_e;
        }
        if (gap < bulk) emit_non_sensory_gap(buf, gap, bulk, out);
    }
    if (!tower) return;
    bool otp = tower->otp_refused > 0 && !tower->n_cells && !tower->deg_q16, arch_f = !otp && tower->cell_face_arch > 0;
    bool force_bin = otp || (!out->sensory_bytes && (tower->w_star == 1 || tower->w_star == C_SIXTEEN));
    for (size_t k = 0; k < out->n; k++) {
        CodecSpan *sp = &out->span[k];
        if (sp->kind == CODEC_SENSORY) { sp->arch_face = true; continue; }
        sp->w_star = otp ? 0 : tower->w_star, sp->delta_star = otp ? 0 : tower->delta_star;
        sp->deg_q16 = otp ? 0 : tower->deg_q16, sp->is_otp = otp, sp->arch_face = arch_f;
        if (force_bin && sp->kind == CODEC_SYMBOLIC)
            sp->kind = CODEC_BINARY, out->symbolic_bytes -= sp->len, out->binary_bytes += sp->len;
    }
    if (force_bin && out->n > 1) {
        size_t w = 0;
        for (size_t k = 0; k < out->n; k++) {
            if (w && out->span[w - 1].kind == out->span[k].kind && out->span[w - 1].is_otp == out->span[k].is_otp &&
                out->span[w - 1].arch_face == out->span[k].arch_face &&
                out->span[w - 1].start + out->span[w - 1].len == out->span[k].start) out->span[w - 1].len += out->span[k].len;
            else out->span[w++] = out->span[k];
        }
        out->n = w;
    }
}
void port_codec_segment(const unsigned char *buf, size_t bulk, const PortCodecConfig *cfg, PortCodecSpans *out) {
    port_codec_segment_tower(buf, bulk, cfg, NULL, out);
}
bool port_codec_lane_has_structure(const unsigned char *buf, size_t len) {
    if (!buf || len < C_FOUR) return false; size_t scan = len < (C_BYTE << C_TWO) ? len : (C_BYTE << C_TWO), uniq = 0, cues = 0, compact = 0;
    size_t cnt[C_BYTE] = {0}, edge[C_BYTE] = {0}, sadj[C_BYTE] = {0}, ldiv[C_BYTE] = {0}, rdiv[C_BYTE] = {0};
    if (entropy_q16_bytes(buf, scan) >= (C_FIVE << HOLD_FRACTION)) return false;
    for (size_t i = 0; i < scan; i++) {
        size_t b = (size_t)buf[i]; if (!cnt[b]++) uniq++;
        if (i && (size_t)buf[i] == (size_t)buf[i - 1]) sadj[b]++;
        if (!i || i + 1 == scan) edge[b]++; }
    if (uniq < C_THREE) return false;
    for (size_t b = 0; b < C_BYTE; b++) {
        if (cnt[b] < C_TWO || sadj[b] || edge[b] > (cnt[b] >> 1)) continue;
        unsigned char ls[C_BYTE] = {0}, rs[C_BYTE] = {0};
        for (size_t i = 1; i + 1 < scan; i++) if ((size_t)buf[i] == b) {
            size_t lb = (size_t)buf[i - 1], rb = (size_t)buf[i + 1]; if (lb != b && !ls[lb]) ls[lb] = 1, ldiv[b]++;
            if (rb != b && !rs[rb]) rs[rb] = 1, rdiv[b]++; }
        if (ldiv[b] >= C_TWO && rdiv[b] >= C_TWO) cues++; }
    if (cues >= C_TWO && uniq <= (C_BYTE >> 1)) return true;
    for (size_t i = 0; i + C_THREE < scan; i++) {
        size_t b = (size_t)buf[i]; if (cnt[b] >= C_THREE && !sadj[b] && ldiv[b] >= C_TWO && rdiv[b] >= C_TWO) compact++;
    }
    return compact >= C_THREE && uniq <= C_SIXTEEN + C_EIGHT; }
unsigned char *port_codec_pack_non_sensory(const unsigned char *buf, const PortCodecSpans *cs, size_t *len_out) {
    if (len_out) *len_out = 0;
    if (!buf || !cs || !cs->symbolic_bytes) return NULL; size_t tot = cs->symbolic_bytes, at = 0; unsigned char *out = malloc(tot + 1);
    if (!out) refuse("a non-sensory codec buffer");
    for (size_t i = 0; i < cs->n; i++) if (cs->span[i].kind == CODEC_SYMBOLIC)
        memcpy(out + at, buf + cs->span[i].start, cs->span[i].len), at += cs->span[i].len;
    out[at] = 0; if (len_out) *len_out = at;
    return out; }

/* ---- BoundaryCodec, CutSR, phi_fix ---------------------------------------------------------- */
static bool bc_eq(const size_t *a, size_t al, const size_t *b, size_t bl) { return al == bl && (!al || !memcmp(a, b, al * sizeof *a)); }
static size_t bc_find(const size_t *buf, size_t len, const size_t *pat, size_t plen, size_t from) {
    if (!plen || from + plen > len) return NONE; for (size_t i = from; i + plen <= len; i++) if (bc_eq(buf + i, plen, pat, plen)) return i;
    return NONE; }
static size_t bc_find_top(const size_t *buf, size_t len, const size_t *pat, size_t plen, size_t ob, size_t cb, bool right) {
    if (!plen || plen > len) return NONE; size_t d = 0, hit = NONE;
    for (size_t i = 0; i < len; i++) {
        if (!d && i + plen <= len && bc_eq(buf + i, plen, pat, plen)) { hit = i; if (!right) return hit; }
        if (ob != NONE && buf[i] == ob) d++;
        else if (cb != NONE && buf[i] == cb && d) d--; }
    return hit; }
static inline void bc_mask_set(span m[BC_MASK_W], size_t sym, bool *wide) {
    if (sym == NONE) return;
    if (sym < C_BYTE) m[sym / SPAN_PLACES] |= (span)1 << (sym % SPAN_PLACES);
    else if (wide) *wide = true;
}
static inline bool bc_mask_hit(const span a[BC_MASK_W], const span b[BC_MASK_W]) {
    span x = 0; for (size_t i = 0; i < BC_MASK_W; i++) x |= a[i] & b[i];
    return x != 0;
}
static inline bool bc_mask_has_all(const span have[BC_MASK_W], const span need[BC_MASK_W]) {
    for (size_t i = 0; i < BC_MASK_W; i++) if ((have[i] & need[i]) != need[i]) return false;
    return true;
}
static void bc_rebuild_masks(BoundaryCodec *bc) {
    memset(bc->all_mask, 0, sizeof bc->all_mask); bc->any_paired = bc->has_wide_cue = false;
    for (size_t c = 0; c < bc->n_codecs; c++) {
        CodecEntry *ce = &bc->codec[c];
        memset(ce->trig_mask, 0, sizeof ce->trig_mask), memset(ce->inc_mask, 0, sizeof ce->inc_mask), memset(ce->paired_mask, 0, sizeof ce->paired_mask);
        if (!ce->settled) continue;
        if (ce->has_paired_line) {
            bc->any_paired = true;
            bc_mask_set(ce->paired_mask, ce->open_br, &bc->has_wide_cue);
            bc_mask_set(ce->paired_mask, ce->close_br, &bc->has_wide_cue);
            bc_mask_set(ce->paired_mask, ce->tok_sep, &bc->has_wide_cue);
        } else {
            for (size_t t = 0; t < ce->n_trig; t++) {
                TriggerSpan *tr = &ce->trig[t];
                memset(tr->req_mask, 0, sizeof tr->req_mask);
                if (tr->paired_line || !tr->len) continue;
                size_t anchor = tr->bytes[0];
                for (size_t k = 0; k < tr->len; k++) {
                    bc_mask_set(tr->req_mask, tr->bytes[k], &bc->has_wide_cue);
                    if (anchor == ce->tok_sep && tr->bytes[k] != ce->tok_sep) anchor = tr->bytes[k];
                }
                bc_mask_set(ce->trig_mask, anchor, &bc->has_wide_cue);
            }
        }
        if (ce->open_br != NONE && ce->close_br != NONE) bc_mask_set(ce->inc_mask, ce->open_br, &bc->has_wide_cue);
        if (ce->fixity == FIX_INFIX) for (size_t x = 0; x < C_BYTE; x++) if (ce->is_op_sym[x]) bc_mask_set(ce->inc_mask, x, NULL);
        for (size_t w = 0; w < BC_MASK_W; w++) bc->all_mask[w] |= ce->trig_mask[w] | ce->inc_mask[w];
    }
}
static void bc_mark_cue_only(BoundaryCodec *bc, const CodecEntry *ce) {
    if (ce->rec_sep < C_BYTE) bc->byte_is_cue[ce->rec_sep] = true;
    if (ce->bind_sym < C_BYTE) bc->byte_is_cue[ce->bind_sym] = true;
    if (ce->open_br < C_BYTE) bc->byte_is_cue[ce->open_br] = true;
    if (ce->close_br < C_BYTE) bc->byte_is_cue[ce->close_br] = true; for (size_t i = 0; i < ce->n_arg_sep; i++) if (ce->arg_sep[i] < C_BYTE) bc->byte_is_cue[ce->arg_sep[i]] = true;
    for (size_t i = 0; i < ce->n_trig; i++) if (!ce->trig[i].paired_line)
        for (size_t k = 0; k < ce->trig[i].len; k++) if (ce->trig[i].bytes[k] != ce->tok_sep && ce->trig[i].bytes[k] < C_BYTE) bc->byte_is_cue[ce->trig[i].bytes[k]] = true; }
static void bc_mark_cue(BoundaryCodec *bc, const CodecEntry *ce) { bc_mark_cue_only(bc, ce), bc_rebuild_masks(bc); }
void boundary_codec_rebuild_masks(BoundaryCodec *bc) {
    if (!bc) return;
    memset(bc->byte_is_cue, 0, sizeof bc->byte_is_cue);
    for (size_t c = 0; c < bc->n_codecs; c++) bc_mark_cue_only(bc, &bc->codec[c]);
    bc_rebuild_masks(bc);
}
void boundary_codec_init(BoundaryCodec *bc) {
    if (!bc) return; memset(bc, 0, sizeof *bc); bc->primary_rec_sep = bc->primary_tok_sep = bc->cut.codec_id = bc->cut.trig_idx = bc->cut.trig_end = NONE;
}
void boundary_codec_reset_cut(BoundaryCodec *bc) {
    if (!bc) return; bc->cut.state = CUT_IDLE, bc->cut.codec_id = bc->cut.trig_idx = bc->cut.trig_end = NONE, bc->cut.open_is_paired = false;
}
bool boundary_codec_is_cue(const BoundaryCodec *bc, size_t sym) { return bc && sym < C_BYTE && bc->byte_is_cue[sym]; }
static bool has_trig(const CodecEntry *ce, const size_t *tb, size_t tl, bool p) {
    for (size_t i = 0; i < ce->n_trig; i++) if (ce->trig[i].paired_line == p && bc_eq(ce->trig[i].bytes, ce->trig[i].len, tb, tl)) return true; return false;
}
size_t boundary_codec_register(BoundaryCodec *bc, size_t rsep, size_t tsep, size_t bsym, size_t ob, size_t cb, const size_t *tb, size_t tlen, bool paired, FixityKind fix) {
    if (!bc) return NONE; size_t tl = tlen > BC_MAX_SPAN ? BC_MAX_SPAN : tlen;
    for (size_t i = 0; i < bc->n_codecs; i++) {
        CodecEntry *ce = &bc->codec[i];
        if (ce->rec_sep == rsep && ce->tok_sep == tsep && ce->bind_sym == bsym && ce->open_br == ob && ce->close_br == cb && ce->has_paired_line == paired && (!tl || has_trig(ce, tb, tl, paired))) {
            if (fix != FIX_NONE && ce->fixity == FIX_NONE) ce->fixity = fix; return i;
        }
    }
    if (bc->n_codecs >= BC_MAX_CODECS) return NONE;
    if (fix == FIX_REGISTER) for (size_t i = 0; i < bc->n_codecs; i++) {
        CodecEntry *ce = &bc->codec[i];
        if (ce->fixity == FIX_REGISTER && ce->rec_sep == rsep && ce->tok_sep == tsep && ce->n_trig < BC_MAX_TRIG && tl && tb && !has_trig(ce, tb, tl, paired)) {
            memcpy(ce->trig[ce->n_trig].bytes, tb, tl * sizeof *tb), ce->trig[ce->n_trig].len = tl, ce->trig[ce->n_trig++].paired_line = paired; return bc_mark_cue(bc, ce), i; }
    }
    size_t id = bc->n_codecs++; CodecEntry *ce = &bc->codec[id]; memset(ce, 0, sizeof *ce); ce->id = id, ce->rec_sep = rsep, ce->tok_sep = tsep, ce->bind_sym = bsym, ce->open_br = ob, ce->close_br = cb;
    ce->turn_sym = ce->pipe_sep = ce->step_sep = NONE, ce->fixity = fix, ce->has_paired_line = paired;
    if (tl && tb) memcpy(ce->trig[ce->n_trig].bytes, tb, tl * sizeof *tb), ce->trig[ce->n_trig].len = tl, ce->trig[ce->n_trig++].paired_line = paired;
    if (bc->primary_rec_sep == NONE && rsep != NONE) bc->primary_rec_sep = rsep;
    if (bc->primary_tok_sep == NONE && tsep != NONE) bc->primary_tok_sep = tsep; bc_mark_cue(bc, ce); return id;
}
static void trim_ws(const size_t *buf, size_t len, size_t tsep, size_t *s_out, size_t *e_out) {
    size_t s = 0, e = len;
    if (tsep != NONE) { while (s < e && buf[s] == tsep) s++; while (e > s && buf[e - 1] == tsep) e--; }
    *s_out = s, *e_out = e; }
static bool discover_pair_dist(const size_t *const *recs, const size_t *lens, size_t n_recs, size_t tsep, size_t *ob, size_t *cb) {
    size_t oc[C_BYTE] = {0}, fp[C_BYTE], lp[C_BYTE] = {0};
    for (size_t b = 0; b < C_BYTE; b++) fp[b] = NONE;
    for (size_t r = 0; r < n_recs; r++) {
        size_t seen[C_BYTE] = {0};
        for (size_t i = 0; i < lens[r]; i++) if (recs[r][i] < C_BYTE) {
            size_t x = recs[r][i]; seen[x]++; if (fp[x] == NONE || i < fp[x]) fp[x] = i;
            if (i > lp[x]) lp[x] = i; }
        for (size_t b = 0; b < C_BYTE; b++) if (seen[b]) oc[b]++; }
    size_t bo = NONE, bc = NONE, bh = 0, bh_ok = 0, bh_sp = 0, bh_r = 0;
    for (size_t o = 0; o < C_BYTE; o++) if (oc[o] >= C_TWO)
        for (size_t c = 0; c < C_BYTE; c++) if (c != o && oc[c] >= C_TWO && fp[o] != NONE && lp[c] > fp[o]) {
            size_t ok = 0, bad_r = 0, span_s = 0;
            for (size_t r = 0; r < n_recs; r++) {
                size_t d = 0, saw = 0, st = NONE; bool rbad = false;
                for (size_t i = 0; i < lens[r]; i++) {
                    if (recs[r][i] == o) { if (!d) st = i; d++, saw++; }
                    else if (recs[r][i] == c) { if (!d) { rbad = true; break; } if (!--d && st != NONE) span_s += i - st, st = NONE; saw++; }
                }
                if (d || rbad) bad_r++;
                else if (saw >= C_TWO) ok++; }
            if (ok >= C_TWO && (ok * C_FOUR >= n_recs * C_THREE || (ok * C_FOUR >= n_recs && !bad_r)) && bad_r * C_SIXTEEN <= n_recs) {
                bool nested = false, has_edge = false, has_inner_only = false;
                size_t in_only[C_BYTE] = {0}, out_seen[C_BYTE] = {0};
                for (size_t r = 0; r < n_recs; r++) {
                    size_t len = lens[r], d = 0, md = 0; if (len && (recs[r][0] == o || recs[r][len - 1] == c)) has_edge = true;
                    bool ri[C_BYTE] = {0}, ro[C_BYTE] = {0};
                    for (size_t i = 0; i < len; i++) {
                        size_t x = recs[r][i];
                        if (x == o) { d++; if (d > md) md = d; continue; }
                        if (x == c) { if (d) d--; continue; }
                        if (x < C_BYTE) {
                            if (d) {
                                bool adj_br = (i && recs[r][i - 1] == o) || (i + 1 < len && recs[r][i + 1] == c); bool self_adj = (i && recs[r][i - 1] == x) || (i + 1 < len && recs[r][i + 1] == x);
                                if (!adj_br && !self_adj) ri[x] = true;
                            } else ro[x] = true;
                        }
                    }
                    if (md >= C_TWO) nested = true;
                    for (size_t x = 0; x < C_BYTE; x++) { if (ri[x]) in_only[x]++; if (ro[x]) out_seen[x]++; }
                }
                for (size_t x = 0; x < C_BYTE && !has_inner_only; x++) if (in_only[x] >= C_TWO && out_seen[x] * C_SIXTEEN <= in_only[x]) has_inner_only = true;
                if (nested || has_edge || has_inner_only) {
                    size_t ws_sep = 0, pairs = 0;
                    if (tsep != NONE) for (size_t r = 0; r < n_recs; r++) {
                        size_t po = bc_find(recs[r], lens[r], &o, 1, 0), pc = po == NONE ? NONE : bc_find(recs[r], lens[r], &c, 1, po + 1);
                        if (pc != NONE && pc > po + 1) { pairs++; if (recs[r][po + 1] == tsep || recs[r][pc - 1] == tsep) ws_sep++; }
                    }
                    size_t rnk = (nested ? C_TWO : 0) + (has_inner_only ? 1 : 0), sc = ok * (rnk + 1), msp = span_s / ok; bool same_ok = ok * C_FOUR >= bh_ok * C_THREE;
                    bool take = (bo == NONE)
                             || (o == bo && same_ok && (rnk > bh_r || (rnk == bh_r && msp < bh_sp)))
                             || (c == bc && same_ok && (rnk > bh_r || (rnk == bh_r && msp > bh_sp)))
                             || (o != bo && c != bc && sc > bh);
                    if (take && (!pairs || ws_sep * C_FOUR < pairs * C_THREE))
                        for (size_t r = 0; r < n_recs; r++) {
                            size_t po = bc_find(recs[r], lens[r], &o, 1, 0), pc = po == NONE ? NONE : bc_find(recs[r], lens[r], &c, 1, po + 1);
                            if (pc != NONE && pc > po + 1) { bo = o, bc = c, bh = sc, bh_ok = ok, bh_sp = msp, bh_r = rnk; break; }
                        }
                }
            }
        }
    if (bo != NONE) { *ob = bo, *cb = bc; return true; }
    return false; }
static size_t discover_trigger_span(const size_t *const *recs, const size_t *lens, size_t n_recs, size_t rsep, size_t tsep, size_t ob, size_t cb, size_t *trig_out) {
    if (n_recs < C_TWO) return 0;
    size_t rc[C_BYTE] = {0}, oc[C_BYTE] = {0}, ec[C_BYTE] = {0}, sa[C_BYTE] = {0}, ll[C_BYTE] = {0}, rl[C_BYTE] = {0}, ld[C_BYTE] = {0}, rd[C_BYTE] = {0};
    for (size_t r = 0; r < n_recs; r++) {
        size_t cr[C_BYTE] = {0}, lp[C_BYTE] = {0}, d = 0, len = lens[r];
        for (size_t i = 0; i < len; i++) {
            size_t x = recs[r][i];
            if (ob != NONE && x == ob) { d++; continue; }
            if (cb != NONE && x == cb) { if (d) d--; continue; }
            if (d || x >= C_BYTE || x == tsep) continue; cr[x]++, lp[x] = i;
            if (!i || i + 1 == len) ec[x]++;
            if (i && recs[r][i - 1] == x) sa[x]++; }
        for (size_t x = 0; x < C_BYTE; x++) if (cr[x]) {
            rc[x]++; if (cr[x] == 1) oc[x]++, ll[x] += lp[x], rl[x] += len > lp[x] + 1 ? len - lp[x] - 1 : 0;
        }
    }
    size_t bx = NONE, bsc = 0;
    for (size_t x = 0; x < C_BYTE; x++) {
        if (rc[x] < C_TWO || oc[x] * C_FOUR < rc[x] * C_THREE || ec[x] * C_SIXTEEN > rc[x] || sa[x] * C_SIXTEEN > rc[x] || ll[x] < rl[x]) continue;
        bool ls[C_BYTE] = {0}, rs[C_BYTE] = {0};
        size_t l3_hit = 0, l3_tot = 0, l3_h[C_FOUR] = {0}, r3_hit = 0, r3_tot = 0, r3_h[C_FOUR] = {0};
        for (size_t r = 0; r < n_recs; r++) {
            size_t p = bc_find_top(recs[r], lens[r], &x, 1, ob, cb, true); if (p == NONE || !p || p + 1 >= lens[r]) continue;
            size_t lb = recs[r][p - 1], rb = recs[r][p + 1]; if (lb == tsep && p >= C_TWO) lb = recs[r][p - C_TWO];
            if (rb == tsep && p + C_TWO < lens[r]) rb = recs[r][p + C_TWO];
            if (lb < C_BYTE && !ls[lb]) ls[lb] = true, ld[x]++;
            if (rb < C_BYTE && !rs[rb]) rs[rb] = true, rd[x]++; size_t hl = 1, hr = 1; bool dl = false, dr = false;
            for (size_t k = 0; k < p; k++) hl = (hl * (C_BYTE + 1)) ^ (recs[r][k] + 1); for (size_t k = p + 1; k < lens[r]; k++) hr = (hr * (C_BYTE + 1)) ^ (recs[r][k] + 1);
            for (size_t q = 0; q < l3_hit && !dl; q++) if (l3_h[q] == hl) dl = true; for (size_t q = 0; q < r3_hit && !dr; q++) if (r3_h[q] == hr) dr = true;
            if (!dl && l3_hit < C_FOUR) l3_h[l3_hit++] = hl;
            if (!dr && r3_hit < C_FOUR) r3_h[r3_hit++] = hr; l3_tot++, r3_tot++;
        }
        if ((ld[x] < C_TWO && !(l3_hit >= C_TWO && l3_tot >= C_TWO)) || (rd[x] < C_TWO && !(r3_hit >= C_TWO && r3_tot >= C_TWO))) continue;
        size_t sc = oc[x] * (ll[x] / oc[x] + 1) * C_SIXTEEN / (rl[x] / oc[x] + 1); if (sc > bsc) bsc = sc, bx = x;
    }
    if (bx == NONE) return 0; size_t tmp[BC_MAX_SPAN], lpos = C_EIGHT, rpos = C_EIGHT + 1, ah = oc[bx]; tmp[lpos] = bx;
    while (lpos > 0) {
        size_t fc[C_BYTE] = {0}, tot = 0, sl = C_EIGHT - lpos + 1;
        for (size_t r = 0; r < n_recs; r++) {
            size_t p = bc_find_top(recs[r], lens[r], &bx, 1, ob, cb, true); if (p != NONE && p >= sl && recs[r][p - sl] < C_BYTE) fc[recs[r][p - sl]]++, tot++;
        }
        size_t m = NONE, mc = 0; for (size_t b = 0; b < C_BYTE; b++) if (fc[b] > mc) m = b, mc = fc[b];
        if (m == NONE || m == ob || m == cb || m == rsep || tot * C_FOUR < ah * C_THREE || mc * C_SIXTEEN < tot * (C_SIXTEEN - 1)) break;
        if (m != tsep && tsep != NONE && lpos < C_EIGHT && tmp[lpos] == tsep) break; tmp[--lpos] = m;
    }
    while (rpos < BC_MAX_SPAN) {
        size_t fc[C_BYTE] = {0}, tot = 0;
        for (size_t r = 0; r < n_recs; r++) {
            size_t p = bc_find_top(recs[r], lens[r], &bx, 1, ob, cb, true), off = p == NONE ? NONE : p + (rpos - C_EIGHT); if (off != NONE && off < lens[r] && recs[r][off] < C_BYTE) fc[recs[r][off]]++, tot++;
        }
        size_t m = NONE, mc = 0; for (size_t b = 0; b < C_BYTE; b++) if (fc[b] > mc) m = b, mc = fc[b];
        if (m == NONE || m == ob || m == cb || m == rsep || tot * C_FOUR < ah * C_THREE || mc * C_SIXTEEN < tot * (C_SIXTEEN - 1)) break;
        if (m != tsep && tsep != NONE && tmp[lpos] == tsep && tmp[rpos - 1] == tsep && rpos - lpos >= C_THREE) break; tmp[rpos++] = m;
    }
    size_t ol = rpos - lpos; memcpy(trig_out, tmp + lpos, ol * sizeof *trig_out); return ol;
}
static size_t match_close(const size_t *b, size_t len, size_t po, size_t ob, size_t cb) {
    if (po == NONE || ob == NONE || cb == NONE) return NONE;
    for (size_t i = po, d = 0; i < len; i++) {
        if (b[i] == ob) d++;
        else if (b[i] == cb && d && !--d) return i; }
    return NONE; }
static size_t split_tok(const size_t *b, size_t s, size_t e, size_t tsep, BcSpan *out, size_t cap) {
    size_t nt = 0;
    for (size_t i = s; i < e && nt < cap; ) {
        while (i < e && b[i] == tsep) i++; if (i >= e) break;
        size_t ts = i; while (i < e && b[i] != tsep) i++;
        out[nt++] = (BcSpan){ts, i - ts};
    }
    return nt; }
static void discover_arg_sep(CodecEntry *ce, const size_t *const *arr, const size_t *lens, size_t n) {
    if (ce->open_br == NONE || ce->close_br == NONE) return;
    size_t as_rec[C_BYTE] = {0}, sa[C_BYTE] = {0}, br_r = 0;
    for (size_t r = 0; r < n; r++) {
        size_t po = bc_find(arr[r], lens[r], &ce->open_br, 1, 0), pc = match_close(arr[r], lens[r], po, ce->open_br, ce->close_br); if (po == NONE || pc == NONE || !po || pc <= po + 1) continue;
        br_r++; bool seen[C_BYTE] = {0};
        for (size_t i = po + 1, d = 1; i < pc; i++) {
            size_t x = arr[r][i];
            if (x == ce->open_br) d++; else if (x == ce->close_br && d) d--;
            else if (d == 1 && x < C_BYTE && x != ce->tok_sep) {
                seen[x] = true; if (i > po + 1 && arr[r][i - 1] == x) sa[x]++;
            }
        }
        for (size_t x = 0; x < C_BYTE; x++) if (seen[x]) as_rec[x]++; }
    for (size_t x = 0; x < C_BYTE && ce->n_arg_sep < BC_MAX_ARG_SEP; x++) {
        if (!br_r || sa[x] || as_rec[x] != br_r) continue; bool inside = true;
        for (size_t r = 0; r < n && inside; r++) {
            size_t po = bc_find(arr[r], lens[r], &ce->open_br, 1, 0), pc = match_close(arr[r], lens[r], po, ce->open_br, ce->close_br);
            if (po != NONE && pc != NONE && (arr[r][po + 1] == x || arr[r][pc - 1] == x)) inside = false; }
        if (inside) ce->arg_sep[ce->n_arg_sep++] = x; }
}
static bool detect_reg_layout(const size_t *const *lhs, const size_t *llens, size_t nl, size_t tsep, size_t *bs_out, size_t *pipe_out, size_t *step_out) {
    if (tsep == NONE || !nl) return false;
    size_t pc[C_BYTE] = {0}, bsc[C_BYTE] = {0}, stc[C_BYTE] = {0}, st_tot = 0, hits = 0;
    for (size_t r = 0; r < nl; r++) {
        BcSpan tok[BC_MAX_FRAMES << 1]; size_t nt = split_tok(lhs[r], 0, llens[r], tsep, tok, BC_MAX_FRAMES << 1); if (nt < C_FOUR + C_THREE) continue;
        for (size_t pi = C_TWO; pi + C_FOUR <= nt; pi++) {
            size_t ni = nt - pi - 1; if (tok[pi].len != 1 || ni < C_FOUR || (ni & C_THREE)) continue; size_t ps = lhs[r][tok[pi].off], fbs = NONE; if (ps >= C_BYTE) continue;
            const size_t *w0 = lhs[r] + tok[0].off; size_t wl0 = tok[0].len;
            for (size_t j = 1; j + 1 < wl0 && fbs == NONE; j++) {
                size_t cb = w0[j]; if (cb >= C_BYTE) continue; bool ok = true;
                for (size_t k = 0; k < pi && ok; k++) {
                    const size_t *w = lhs[r] + tok[k].off; size_t wl = tok[k].len, cnt = 0; for (size_t q = 1; q + 1 < wl; q++) if (w[q] == cb) cnt++;
                    if (cnt != 1) ok = false; }
                if (ok) fbs = cb; }
            if (fbs == NONE) continue; pc[ps]++, bsc[fbs]++, hits++;
            if (ni >= C_EIGHT) {
                size_t sb = lhs[r][tok[pi + C_FOUR].off + tok[pi + C_FOUR].len - 1]; size_t lb = lhs[r][tok[nt - 1].off + tok[nt - 1].len - 1]; if (sb < C_BYTE && sb != lb) stc[sb]++, st_tot++;
            }
            break; }
    }
    if (hits < C_TWO && hits * C_TWO < nl) return false; size_t bp = NONE, bpc = 0, bb = NONE, bbc = 0, bs = NONE, bsc2 = 0;
    for (size_t x = 0; x < C_BYTE; x++) {
        if (pc[x] > bpc) bp = x, bpc = pc[x];
        if (bsc[x] > bbc) bb = x, bbc = bsc[x];
        if (stc[x] > bsc2) bs = x, bsc2 = stc[x]; }
    if (bp == NONE || bb == NONE || bpc * C_TWO < nl) return false; *bs_out = bb, *pipe_out = bp, *step_out = (st_tot && bsc2 * C_FOUR >= st_tot * C_THREE) ? bs : NONE; return true;
}
static void learn_roles(CodecEntry *ce, const size_t *const *lhs, const size_t *llens, size_t n) {
    memset(ce->is_op_sym, 0, sizeof ce->is_op_sym), memset(ce->is_arg_sym, 0, sizeof ce->is_arg_sym); ce->n_op_syms = ce->n_arg_syms = 0;
    size_t cnt[C_BYTE] = {0}, edge[C_BYTE] = {0}, sa[C_BYTE] = {0}, rc[C_BYTE] = {0}, mt[C_BYTE] = {0};
    for (size_t r = 0; r < n; r++) {
        const size_t *b = lhs[r]; size_t len = llens[r]; bool seen[C_BYTE] = {0};
        for (size_t i = 0; i < len; i++) {
            size_t x = b[i]; bool is_as = false; if (x >= C_BYTE || x == ce->tok_sep || x == ce->open_br || x == ce->close_br) continue;
            for (size_t a = 0; a < ce->n_arg_sep; a++) if (ce->arg_sep[a] == x) is_as = true; if (is_as) continue;
            cnt[x]++; if (!seen[x]) seen[x] = true, rc[x]++; if (i && b[i - 1] == x) sa[x]++;
            if (!i || i + 1 == len || b[i - 1] == ce->open_br || b[i + 1] == ce->close_br) edge[x]++;
            else if (ce->tok_sep != NONE && b[i - 1] == ce->tok_sep && b[i + 1] == ce->tok_sep) mt[x]++;
            else if (b[i - 1] == ce->tok_sep || b[i + 1] == ce->tok_sep) edge[x]++; }
    }
    bool allow_in = (ce->fixity == FIX_INFIX);
    for (size_t x = 0; x < C_BYTE; x++) if (cnt[x]) {
        if ((allow_in && !edge[x] && !sa[x] && rc[x] >= C_TWO) || (allow_in && mt[x] >= C_TWO && !edge[x])) ce->is_op_sym[x] = true, ce->n_op_syms++;
        else ce->is_arg_sym[x] = true, ce->n_arg_syms++; }
}
void boundary_codec_discover(BoundaryCodec *bc, const size_t *const *recs, const size_t *lens, size_t n_recs, size_t rsep, size_t tsep, size_t bsym, const bool *iso, const bool *isc, size_t K) {
    if (!bc || !recs || !lens || n_recs < C_TWO) return; size_t ob = NONE, cb = NONE, trig[BC_MAX_SPAN]; (void)discover_pair_dist(recs, lens, n_recs, tsep, &ob, &cb);
    (void)iso, (void)isc, (void)K; size_t tlen = discover_trigger_span(recs, lens, n_recs, rsep, tsep, ob, cb, trig); if (!tlen) return;
    const size_t **lhs = nought(n_recs, sizeof *lhs); size_t *llens = nought(n_recs, sizeof *llens), nl = 0, br_r = 0, post_c = 0, l_bs = NONE, l_pipe = NONE, l_step = NONE;
    for (size_t r = 0; r < n_recs; r++) {
        size_t p = bc_find_top(recs[r], lens[r], trig, tlen, ob, cb, true); if (p == NONE || !p) continue;
        lhs[nl] = recs[r], llens[nl] = p; size_t po = ob != NONE ? bc_find(recs[r], p, &ob, 1, 0) : NONE, pc = match_close(recs[r], p, po, ob, cb);
        if (po != NONE && pc != NONE && po > 0 && pc > po + 1) br_r++;
        else if (tsep != NONE) {
            size_t s0 = 0, e0 = p; trim_ws(recs[r], p, tsep, &s0, &e0); BcSpan tk[BC_MAX_ARGS]; size_t nt = split_tok(recs[r], s0, e0, tsep, tk, BC_MAX_ARGS); if (nt >= C_THREE && tk[nt - 1].len > 1) post_c++;
        }
        nl++; }
    bool is_reg = detect_reg_layout(lhs, llens, nl, tsep, &l_bs, &l_pipe, &l_step);
    FixityKind fx = (nl && br_r * C_TWO >= nl) ? FIX_PREFIX : (is_reg ? FIX_REGISTER : (nl && post_c * C_TWO >= nl ? FIX_POSTFIX : (nl ? FIX_INFIX : FIX_NONE))); size_t eff_bs = is_reg ? l_bs : bsym;
    size_t id = boundary_codec_register(bc, rsep, tsep, eff_bs, ob, cb, trig, tlen, false, fx);
    if (id == NONE) { free(lhs), free(llens); return; }
    CodecEntry *ce = &bc->codec[id]; ce->n_records = n_recs, ce->settled = true;
    if (is_reg) ce->bind_sym = l_bs, ce->pipe_sep = l_pipe, ce->step_sep = l_step, ce->fixity = FIX_REGISTER;
    else if (fx == FIX_PREFIX) discover_arg_sep(ce, lhs, llens, nl); if (nl) learn_roles(ce, lhs, llens, nl);
    bc_mark_cue(bc, ce), free(lhs), free(llens); }
void boundary_codec_discover_paired(BoundaryCodec *bc, const size_t *const *prevs, const size_t *plens, const size_t *const *recs, const size_t *lens, size_t n_pairs,
                                    size_t rsep, size_t tsep, const bool *iso, const bool *isc, size_t K) {
    if (!bc || rsep == NONE || n_pairs < C_TWO) return; size_t ob = NONE, cb = NONE; const size_t **fprev = nought(n_pairs, sizeof *fprev); size_t *fplen = nought(n_pairs, sizeof *fplen), nf = 0;
    for (size_t r = 0; r < n_pairs; r++) if (plens[r] >= C_THREE && lens[r] >= 1 && lens[r] * C_TWO <= plens[r])
        fprev[nf] = prevs[r], fplen[nf] = plens[r], nf++;
    if (nf >= C_TWO) (void)discover_pair_dist(fprev, fplen, nf, tsep, &ob, &cb); (void)iso, (void)isc, (void)K; free(fprev), free(fplen);
    size_t pairs = 0, short_r = 0, dup_l = 0, det_ok = 0, rbuf[C_BYTE * C_TWO], rn = 0;
    for (size_t r = 0; r < n_pairs; r++) {
        size_t l0 = plens[r], l1 = lens[r]; if (l0 < C_THREE || !l1 || l1 > l0) continue;
        bool has_br = ob != NONE && cb != NONE && bc_find(prevs[r], l0, &ob, 1, 0) != NONE && bc_find(prevs[r], l0, &cb, 1, 0) != NONE; bool has_sp = tsep != NONE && bc_find(prevs[r], l0, &tsep, 1, 0) != NONE;
        if (!has_br && !has_sp) continue; pairs++; if (l1 * C_TWO <= l0) short_r++;
        for (size_t j = 0; j < l1 && rn < C_BYTE * C_TWO; j++) rbuf[rn++] = recs[r][j];
        for (size_t q = 0; q < r; q++) if (bc_eq(prevs[r], l0, prevs[q], plens[q])) { dup_l++; if (bc_eq(recs[r], l1, recs[q], lens[q])) det_ok++; break; }
    }
    if (pairs < C_TWO || short_r * C_FOUR < pairs * C_THREE || (dup_l && det_ok < dup_l)) return; size_t hr = entropy_q16_words(rbuf, rn);
    if (hr < ((size_t)1 << (HOLD_FRACTION - 1))) return; size_t id = boundary_codec_register(bc, rsep, tsep, NONE, ob, cb, &rsep, 1, true, FIX_PREFIX);
    if (id == NONE) return; CodecEntry *ce = &bc->codec[id]; ce->pair_left_h_q16 = hr, ce->pair_cond_h_q16 = 0, ce->n_records = pairs, ce->settled = true;
    discover_arg_sep(ce, prevs, plens, n_pairs); bc_mark_cue(bc, ce); }

CutSRState cut_sr_classify_masked(const BoundaryCodec *bc, const size_t *prev, size_t plen, const span *prev_mask, const size_t *buf, size_t len, const span *sym_mask, size_t *cout, size_t *tout, size_t *tpout, size_t *roout) {
    if (cout) *cout = NONE; if (tout) *tout = NONE; if (tpout) *tpout = NONE; if (roout) *roout = NONE;
    if (!bc || (!len && !plen)) return CUT_IDLE;
    bool use_sm = sym_mask && !bc->has_wide_cue, use_pm = prev_mask && !bc->has_wide_cue;
    if (use_sm && (!plen || !bc->any_paired) && !bc_mask_hit(sym_mask, bc->all_mask)) return CUT_STIM;
    size_t best_c = NONE, best_t = NONE, best_p = NONE, best_l = 0, best_spec = 0;
    if (!use_sm || bc_mask_hit(sym_mask, bc->all_mask)) for (size_t c = 0; c < bc->n_codecs; c++) {
        const CodecEntry *ce = &bc->codec[c]; if (!ce->settled || ce->has_paired_line) continue;
        if (use_sm && !bc_mask_hit(sym_mask, ce->trig_mask)) continue;
        if (ce->rec_sep != NONE && ce->rec_sep != bc->primary_rec_sep && len > 1) {
            bool has_rs = use_sm && ce->rec_sep < C_BYTE ? ((sym_mask[ce->rec_sep / SPAN_PLACES] & ((span)1 << (ce->rec_sep % SPAN_PLACES))) != 0) : true;
            if (has_rs && bc_find(buf, len - 1, &ce->rec_sep, 1, 0) != NONE) continue;
        }
        for (size_t t = 0; t < ce->n_trig; t++) {
            const TriggerSpan *tr = &ce->trig[t]; if (tr->paired_line || !tr->len || tr->len > len) continue;
            if (use_sm && !bc_mask_has_all(sym_mask, tr->req_mask)) continue;
            size_t p = bc_find_top(buf, len, tr->bytes, tr->len, ce->open_br, ce->close_br, true); if (p == NONE || !p) continue;
            size_t spec = 1;
            if (ce->fixity == FIX_PREFIX && ce->open_br != NONE && ce->close_br != NONE) {
                if (bc_find(buf, p, &ce->open_br, 1, 0) == NONE || bc_find(buf, p, &ce->close_br, 1, 0) == NONE) continue;
                spec = C_FOUR;
            } else if (ce->fixity == FIX_REGISTER && ce->pipe_sep != NONE) {
                if (bc_find(buf, p, &ce->pipe_sep, 1, 0) == NONE) continue;
                spec = C_FOUR;
            } else if (ce->fixity == FIX_POSTFIX) {
                if (ce->tok_sep != NONE && bc_find(buf, p, &ce->tok_sep, 1, 0) == NONE) continue;
                spec = C_TWO;
            } else if (ce->fixity == FIX_INFIX) {
                bool has_op = !ce->n_op_syms;
                for (size_t k = 1; k + 1 < p && !has_op; k++) if (buf[k] < C_BYTE && ce->is_op_sym[buf[k]]) has_op = true;
                if (!has_op) continue;
                spec = ce->n_op_syms ? C_THREE : 1;
            }
            if (tr->len > best_l || (tr->len == best_l && spec > best_spec)) best_c = c, best_t = t, best_p = p, best_l = tr->len, best_spec = spec; }
    }
    if (best_c != NONE) {
        const CodecEntry *be = &bc->codec[best_c]; size_t ro = best_p + best_l;
        if (be->fixity == FIX_REGISTER && be->bind_sym != NONE && ro < len) {
            size_t bp = NONE;
            for (size_t k = ro; k < len && buf[k] != be->tok_sep; k++) if (buf[k] == be->bind_sym) { bp = k; break; }
            if (bp != NONE && bp + 1 == len) ro = len; }
        if (cout) *cout = best_c; if (tout) *tout = best_t; if (tpout) *tpout = best_p; if (roout) *roout = ro;
        if (ro >= len) return CUT_OPEN_TRIG; return (be->rec_sep != NONE && buf[len - 1] == be->rec_sep) ? CUT_CLOSED : CUT_RESP;
    }
    if (plen && bc->any_paired) for (size_t c = 0; c < bc->n_codecs; c++) {
        const CodecEntry *ce = &bc->codec[c]; if (!ce->settled || !ce->has_paired_line) continue;
        if (use_pm && !bc_mask_hit(prev_mask, ce->paired_mask)) continue;
        bool ok = (ce->open_br != NONE && ce->close_br != NONE && bc_find(prev, plen, &ce->open_br, 1, 0) != NONE && bc_find(prev, plen, &ce->close_br, 1, 0) != NONE)
               || (ce->tok_sep != NONE && bc_find(prev, plen, &ce->tok_sep, 1, 0) != NONE);
        if (!ok) continue;
        if (cout) *cout = c; if (tout) *tout = 0; if (tpout) *tpout = plen; if (roout) *roout = 0;
        if (!len) return CUT_OPEN_TRIG; return (ce->rec_sep != NONE && buf[len - 1] == ce->rec_sep) ? CUT_CLOSED : CUT_RESP;
    }
    if (use_sm && !bc_mask_hit(sym_mask, bc->all_mask)) return CUT_STIM;
    size_t inc_c = NONE, inc_n = 0;
    for (size_t c = 0; c < bc->n_codecs; c++) {
        const CodecEntry *ce = &bc->codec[c]; if (!ce->settled) continue;
        if (use_sm && !bc_mask_hit(sym_mask, ce->inc_mask)) continue;
        if (ce->rec_sep != NONE) {
            if (use_sm && ce->rec_sep < C_BYTE) {
                if (sym_mask[ce->rec_sep / SPAN_PLACES] & ((span)1 << (ce->rec_sep % SPAN_PLACES))) continue;
            } else if (bc_find(buf, len, &ce->rec_sep, 1, 0) != NONE) continue;
        }
        bool hit = (ce->open_br != NONE && ce->close_br != NONE && bc_find(buf, len, &ce->open_br, 1, 0) != NONE && bc_find(buf, len, &ce->close_br, 1, 0) != NONE);
        if (!hit && ce->fixity == FIX_INFIX && ce->n_arg_syms) {
            bool ts_ok = ce->tok_sep != NONE ? (bc_find(buf, len, &ce->tok_sep, 1, 0) != NONE)
                                             : (bc->primary_tok_sep == NONE || ce->rec_sep != bc->primary_rec_sep || bc_find(buf, len, &bc->primary_tok_sep, 1, 0) == NONE);
            bool alpha_ok = ts_ok;
            for (size_t i = 0; i < len && alpha_ok; i++) {
                size_t x = buf[i];
                if (x >= C_BYTE) { alpha_ok = false; break; }
                if (!ce->is_arg_sym[x] && !ce->is_op_sym[x] && x != ce->tok_sep && x != ce->open_br && x != ce->close_br) alpha_ok = false;
            }
            if (alpha_ok) for (size_t i = 1; i + 1 < len && !hit; i++) if (buf[i] < C_BYTE && ce->is_op_sym[buf[i]]) hit = true;
        }
        if (hit && (inc_c == NONE || ce->n_records > inc_n)) inc_c = c, inc_n = ce->n_records; }
    if (inc_c != NONE) { if (cout) *cout = inc_c; if (tout) *tout = 0; return CUT_INCOMPLETE; }
    return CUT_STIM; }
CutSRState cut_sr_classify(const BoundaryCodec *bc, const size_t *prev, size_t plen, const size_t *buf, size_t len, size_t *cout, size_t *tout, size_t *tpout, size_t *roout) {
    return cut_sr_classify_masked(bc, prev, plen, NULL, buf, len, NULL, cout, tout, tpout, roout); }
void cut_sr_record_outcome(CutSRMachine *cm, bool was_open, bool ans) {
    if (!cm) return;
    if (was_open) { if (ans) cm->open_ev.carried++; else cm->open_ev.missed++; }
    else { if (ans) cm->echo_ev.missed++; else cm->echo_ev.carried++; }
}
size_t cut_sr_echo_damp_q16(const CutSRMachine *cm) {
    size_t one = (size_t)1 << HOLD_FRACTION; if (!cm || cm->state != CUT_OPEN_TRIG) return one;
    size_t damp = (size_t)(((unsigned __int128)one * (cm->open_ev.missed + 1)) / (cm->open_ev.carried + cm->open_ev.missed + C_TWO)); return damp ? damp : 1; }

static size_t cf_alloc(CallForest *out, FixityKind fix, size_t cid, size_t par, size_t dep) {
    if (out->n_frames >= BC_MAX_FRAMES) return NONE; size_t id = out->n_frames++; CallFrame *f = &out->frame[id];
    memset(f, 0, sizeof *f); for (size_t i = 0; i < BC_MAX_ARGS; i++) f->arg_frame[i] = NONE;
    f->fixity = fix, f->codec_id = cid, f->parent = par, f->depth = dep, f->trig_pos = f->resp_off = NONE; return id; }
static void strip_parens(const size_t *buf, size_t *s, size_t *e, size_t ob, size_t cb) {
    if (ob == NONE || cb == NONE) return;
    while (*e > *s + 1 && buf[*s] == ob && buf[*e - 1] == cb) {
        size_t d = 0; bool ok = true;
        for (size_t i = *s; i < *e; i++) {
            if (buf[i] == ob) d++;
            else if (buf[i] == cb && (!d || (!--d && i + 1 < *e))) { ok = false; break; }
        }
        if (ok && !d) (*s)++, (*e)--; else break; }
}
static size_t parse_expr(const CodecEntry *ce, const size_t *buf, size_t s, size_t e, size_t par, size_t dep, CallForest *out) {
    if (s >= e || dep >= BC_MAX_FRAMES) return NONE; size_t ds = 0, de = e - s; trim_ws(buf + s, de, ce->tok_sep, &ds, &de), s += ds, e = s + (de - ds);
    strip_parens(buf, &s, &e, ce->open_br, ce->close_br); ds = 0, de = e - s, trim_ws(buf + s, de, ce->tok_sep, &ds, &de), s += ds, e = s + (de - ds); if (s >= e) return NONE;
    if (ce->open_br != NONE && ce->close_br != NONE && buf[e - 1] == ce->close_br) {
        size_t po = NONE;
        for (size_t i = s + 1; i < e; i++) if (buf[i] == ce->open_br) { po = i; break; }
        bool match_end = false;
        if (po != NONE) for (size_t i = po, d = 0; i < e; i++) {
            if (buf[i] == ce->open_br) d++;
            else if (buf[i] == ce->close_br && !--d) { match_end = (i + 1 == e); break; }
        }
        if (match_end) {
            size_t id = cf_alloc(out, FIX_PREFIX, ce->id, par, dep); if (id == NONE) return NONE;
            size_t os = 0, oe = po - s; trim_ws(buf + s, oe, ce->tok_sep, &os, &oe);
            out->frame[id].op = (BcSpan){s + os, oe - os};
            for (size_t cur = po + 1, lim = e - 1, bd = 0, i = cur; i <= lim; i++) {
                bool is_s = i == lim;
                if (!is_s && !bd) {
                    for (size_t a = 0; a < ce->n_arg_sep; a++) if (buf[i] == ce->arg_sep[a]) is_s = true; if (!ce->n_arg_sep && ce->tok_sep != NONE && buf[i] == ce->tok_sep) is_s = true;
                }
                if (!is_s) { if (buf[i] == ce->open_br) bd++; else if (buf[i] == ce->close_br && bd) bd--; continue; }
                if (i > cur && out->frame[id].n_args < BC_MAX_ARGS) {
                    size_t as = 0, ae = i - cur; trim_ws(buf + cur, ae, ce->tok_sep, &as, &ae);
                    if (ae > as) {
                        size_t ai = out->frame[id].n_args++;
                        out->frame[id].args[ai] = (BcSpan){cur + as, ae - as};
                        out->frame[id].arg_frame[ai] = parse_expr(ce, buf, cur + as, cur + ae, id, dep + 1, out); }
                }
                cur = i + 1; }
            return id; }
    }
    if (ce->fixity != FIX_POSTFIX && ce->fixity != FIX_REGISTER) {
        size_t op_p = NONE, bd = 0;
        for (size_t i = s + 1; i + 1 < e; i++) {
            if (ce->open_br != NONE && buf[i] == ce->open_br) { bd++; continue; }
            if (ce->close_br != NONE && buf[i] == ce->close_br) { if (bd) bd--; continue; }
            if (!bd && buf[i] < C_BYTE && ce->is_op_sym[buf[i]] && buf[i] != ce->tok_sep) op_p = i; }
        if (op_p != NONE) {
            size_t id = cf_alloc(out, FIX_INFIX, ce->id, par, dep); if (id == NONE) return NONE;
            size_t ls = 0, le = op_p - s, rs = 0, re = e - (op_p + 1); trim_ws(buf + s, le, ce->tok_sep, &ls, &le), trim_ws(buf + op_p + 1, re, ce->tok_sep, &rs, &re);
            out->frame[id].op = (BcSpan){op_p, 1}, out->frame[id].n_args = C_TWO;
            out->frame[id].args[0] = (BcSpan){s + ls, le - ls}, out->frame[id].args[1] = (BcSpan){op_p + 1 + rs, re - rs};
            out->frame[id].arg_frame[0] = parse_expr(ce, buf, s + ls, s + le, id, dep + 1, out); out->frame[id].arg_frame[1] = parse_expr(ce, buf, op_p + 1 + rs, op_p + 1 + re, id, dep + 1, out); return id;
        }
    }
    if (ce->tok_sep != NONE) {
        BcSpan tok[BC_MAX_ARGS]; size_t nt = split_tok(buf, s, e, ce->tok_sep, tok, BC_MAX_ARGS);
        if (nt >= C_THREE) {
            bool inf = (nt == C_THREE && ce->fixity == FIX_INFIX); size_t id = cf_alloc(out, inf ? FIX_INFIX : FIX_POSTFIX, ce->id, par, dep); if (id == NONE) return NONE;
            out->frame[id].op = inf ? tok[1] : tok[nt - 1];
            if (inf) out->frame[id].args[0] = tok[0], out->frame[id].args[1] = tok[C_TWO], out->frame[id].n_args = C_TWO;
            else for (size_t k = 0; k + 1 < nt && k < BC_MAX_ARGS; k++) out->frame[id].args[k] = tok[k], out->frame[id].n_args++; return id;
        }
    }
    return NONE;
}
static size_t parse_reg_dag(const CodecEntry *ce, const size_t *lhs, size_t llen, CallForest *out) {
    if (ce->tok_sep == NONE || ce->pipe_sep == NONE || ce->bind_sym == NONE) return NONE;
    BcSpan tok[BC_MAX_FRAMES << 1]; size_t nt = split_tok(lhs, 0, llen, ce->tok_sep, tok, BC_MAX_FRAMES << 1), pi = NONE;
    for (size_t i = 1; i + C_FOUR < nt; i++) if (tok[i].len == 1 && lhs[tok[i].off] == ce->pipe_sep) { pi = i; break; }
    if (pi == NONE || ((nt - pi - 1) & C_THREE)) return NONE;
    BcSpan en[BC_MAX_FRAMES], ev[BC_MAX_FRAMES]; size_t ef[BC_MAX_FRAMES], ne = 0, last = NONE;
    for (size_t k = 0; k < pi && ne < BC_MAX_FRAMES; k++) {
        size_t bp = bc_find(lhs + tok[k].off, tok[k].len, &ce->bind_sym, 1, 0);
        if (bp == NONE || !bp || bp + 1 >= tok[k].len) return NONE;
        en[ne] = (BcSpan){tok[k].off, bp}, ev[ne] = (BcSpan){tok[k].off + bp + 1, tok[k].len - bp - 1}, ef[ne++] = NONE;
    }
    for (size_t i = pi + 1; i + C_THREE < nt; i += C_FOUR) {
        BcSpan s2 = tok[i + C_THREE];
        if (ce->step_sep != NONE && s2.len > 1 && lhs[s2.off + s2.len - 1] == ce->step_sep) s2.len--;
        size_t fid = cf_alloc(out, FIX_REGISTER, ce->id, NONE, i);
        if (fid == NONE) return NONE;
        out->frame[fid].op = tok[i], out->frame[fid].n_args = C_TWO;
        BcSpan src[C_TWO] = {tok[i + C_TWO], s2};
        for (size_t a = 0; a < C_TWO; a++) {
            size_t hit = NONE;
            for (size_t q = ne; q-- > 0;) if (bc_eq(lhs + en[q].off, en[q].len, lhs + src[a].off, src[a].len)) { hit = q; break; }
            if (hit == NONE) return NONE;
            out->frame[fid].args[a] = ev[hit], out->frame[fid].arg_frame[a] = ef[hit];
        }
        size_t dh = NONE;
        for (size_t q = 0; q < ne; q++) if (bc_eq(lhs + en[q].off, en[q].len, lhs + tok[i + 1].off, tok[i + 1].len)) { dh = q; break; }
        if (dh != NONE) ef[dh] = fid, ev[dh] = (BcSpan){0, 0};
        else if (ne < BC_MAX_FRAMES) en[ne] = tok[i + 1], ev[ne] = (BcSpan){0, 0}, ef[ne++] = fid;
        last = fid;
    }
    return last;
}
static bool cf_leaves_in(const CallForest *cf, size_t fid, const size_t *b, BcSpan p0, BcSpan p1) {
    if (fid == NONE || fid >= cf->n_frames) return false;
    const CallFrame *f = &cf->frame[fid];
    if (!f->n_args) return false;
    for (size_t a = 0; a < f->n_args; a++) {
        if (f->arg_frame[a] != NONE) { if (!cf_leaves_in(cf, f->arg_frame[a], b, p0, p1)) return false; }
        else if (!bc_eq(b + f->args[a].off, f->args[a].len, b + p0.off, p0.len) && !bc_eq(b + f->args[a].off, f->args[a].len, b + p1.off, p1.len)) return false;
    }
    return true;
}
bool boundary_codec_parse_def(const CodecEntry *ce, const size_t *p2, size_t p2l, const size_t *p1, size_t p1l, BcSpan *fn_out, BcSpan prm[C_TWO], CallForest *body_out) {
    if (!ce || !p2 || !p1 || p2l < C_EIGHT || p1l < C_FOUR || ce->tok_sep == NONE || ce->open_br == NONE || ce->close_br == NONE) return false;
    size_t po = bc_find(p2, p2l, &ce->open_br, 1, 0), pc = match_close(p2, p2l, po, ce->open_br, ce->close_br);
    if (po == NONE || pc == NONE || pc + C_TWO != p2l) return false;
    size_t sp = NONE;
    for (size_t i = 0; i < po; i++) if (p2[i] == ce->tok_sep) { if (sp != NONE) return false; sp = i; }
    if (sp == NONE || !sp || sp + 1 >= po) return false;
    *fn_out = (BcSpan){sp + 1, po - sp - 1};
    size_t np = 0, cur = po + 1;
    for (size_t i = cur; i <= pc && np < C_TWO; i++) {
        bool sep = i == pc;
        for (size_t a = 0; a < ce->n_arg_sep && !sep; a++) if (p2[i] == ce->arg_sep[a]) sep = true;
        if (!sep) continue;
        size_t s0 = 0, e0 = i - cur; trim_ws(p2 + cur, e0, ce->tok_sep, &s0, &e0);
        if (e0 <= s0) return false;
        prm[np++] = (BcSpan){cur + s0, e0 - s0}, cur = i + 1;
    }
    if (np != C_TWO) return false;
    size_t bs = 0, be = p1l; trim_ws(p1, p1l, ce->tok_sep, &bs, &be);
    size_t sp1 = NONE; for (size_t i = bs; i < be; i++) if (p1[i] == ce->tok_sep) { sp1 = i; break; }
    if (sp1 == NONE || sp1 + 1 >= be) return false;
    memset(body_out, 0, sizeof *body_out), body_out->root = parse_expr(ce, p1, sp1 + 1, be, NONE, 0, body_out); return body_out->root != NONE && cf_leaves_in(body_out, body_out->root, p1, prm[0], prm[1]);
}
bool boundary_codec_parse_fixity(const BoundaryCodec *bc, const size_t *prev, size_t plen, const size_t *buf, size_t len, size_t hint, CallForest *out) {
    if (!bc || !out) return false;
    memset(out, 0, sizeof *out), out->root = NONE; size_t cid = NONE, tid = NONE, tpos = NONE, roff = NONE;
    CutSRState st = CUT_IDLE;
    if (hint != NONE && hint < bc->n_codecs) {
        cid = hint; const CodecEntry *hc = &bc->codec[cid];
        if (hc->has_paired_line) { if (!plen) return false; tpos = plen, roff = 0, tid = 0, st = !len ? CUT_OPEN_TRIG : CUT_RESP; }
        else {
            bool matched = false;
            for (size_t t = 0; t < hc->n_trig && !matched; t++) {
                size_t p = bc_find_top(buf, len, hc->trig[t].bytes, hc->trig[t].len, hc->open_br, hc->close_br, true);
                if (p != NONE && p) {
                    tpos = p, roff = p + hc->trig[t].len, tid = t;
                    if (hc->fixity == FIX_REGISTER && hc->bind_sym != NONE && roff < len) {
                        for (size_t k = roff; k < len && buf[k] != hc->tok_sep; k++) if (buf[k] == hc->bind_sym && k + 1 == len) { roff = len; break; }
                    }
                    st = roff >= len ? CUT_OPEN_TRIG : CUT_RESP, matched = true;
                }
            }
            if (!matched) return false;
        }
        out->cut_state = st;
    } else {
        st = cut_sr_classify(bc, prev, plen, buf, len, &cid, &tid, &tpos, &roff); out->cut_state = st;
    }
    if (cid == NONE || cid >= bc->n_codecs || st == CUT_IDLE || st == CUT_STIM) return false;
    const CodecEntry *ce = &bc->codec[cid]; const size_t *lhs = ce->has_paired_line ? prev : buf;
    size_t llen = ce->has_paired_line ? plen : (tpos != NONE ? tpos : len); const size_t *rhs = ce->has_paired_line ? buf : (roff != NONE && roff < len ? buf + roff : NULL);
    size_t rlen = ce->has_paired_line ? len : (roff != NONE && roff < len ? len - roff : 0), rs = 0, re = 0;
    if (rhs && rlen && ce->rec_sep != NONE && rhs[rlen - 1] == ce->rec_sep) rlen--;
    if (rhs && rlen) trim_ws(rhs, rlen, ce->tok_sep, &rs, &re);
    size_t root = ce->fixity == FIX_REGISTER ? parse_reg_dag(ce, lhs, llen, out) : parse_expr(ce, lhs, 0, llen, NONE, 0, out);
    if (root == NONE) return false;
    CallFrame *rf = &out->frame[root]; rf->trig_idx = tid, rf->trig_pos = tpos, rf->resp_off = roff, rf->open_trig = (st == CUT_OPEN_TRIG);
    if (ce->has_paired_line) rf->fixity = FIX_PAIRED_LINE;
    if (rhs && re > rs) {
        size_t boff = ce->has_paired_line ? 0 : roff, bp = (ce->fixity == FIX_REGISTER && ce->bind_sym != NONE) ? bc_find(rhs + rs, re - rs, &ce->bind_sym, 1, 0) : NONE;
        if (bp != NONE && bp + 1 < re - rs) rf->out_reg = (BcSpan){boff + rs, bp}, rf->outs[0] = (BcSpan){boff + rs + bp + 1, re - rs - bp - 1}, rf->n_outs = 1;
        else rf->outs[0] = (BcSpan){boff + rs, re - rs}, rf->n_outs = 1;
    }
    out->root = root; return true;
}
void boundary_codec_io(Io *io, BoundaryCodec *bc) {
    io_word(io, "bcodec"); io_size(io, &bc->n_codecs);
    if (bc->n_codecs > BC_MAX_CODECS) refuse("too many codecs");
    io_size(io, &bc->primary_rec_sep), io_size(io, &bc->primary_tok_sep); io_bytes(io, bc->byte_is_cue, sizeof bc->byte_is_cue);
    io_size(io, &bc->total_records); size_t cs = (size_t)bc->cut.state; io_size(io, &cs); bc->cut.state = (CutSRState)cs;
    io_size(io, &bc->cut.codec_id), io_size(io, &bc->cut.trig_idx), io_size(io, &bc->cut.trig_end); io_bool(io, &bc->cut.open_is_paired);
    io_size(io, &bc->cut.open_ev.carried), io_size(io, &bc->cut.open_ev.missed); io_size(io, &bc->cut.echo_ev.carried), io_size(io, &bc->cut.echo_ev.missed);
    for (size_t i = 0; i < bc->n_codecs; i++) {
        CodecEntry *ce = &bc->codec[i]; io_size(io, &ce->id), io_size(io, &ce->rec_sep), io_size(io, &ce->tok_sep), io_size(io, &ce->n_arg_sep);
        if (ce->n_arg_sep > BC_MAX_ARG_SEP) refuse("too many arg_sep");
        io_bytes(io, ce->arg_sep, sizeof ce->arg_sep); io_size(io, &ce->bind_sym), io_size(io, &ce->open_br), io_size(io, &ce->close_br), io_size(io, &ce->turn_sym);
        io_size(io, &ce->pipe_sep), io_size(io, &ce->step_sep); io_size(io, &ce->n_trig);
        if (ce->n_trig > BC_MAX_TRIG) refuse("too many triggers");
        for (size_t t = 0; t < ce->n_trig; t++) {
            TriggerSpan *tr = &ce->trig[t]; io_size(io, &tr->len);
            if (tr->len > BC_MAX_SPAN) refuse("trigger too long");
            io_bytes(io, tr->bytes, tr->len * sizeof *tr->bytes); io_bool(io, &tr->paired_line), io_bool(io, &tr->is_echo);
            io_size(io, &tr->open_hits), io_size(io, &tr->total_hits);
        }
        size_t fx = (size_t)ce->fixity; io_size(io, &fx); ce->fixity = (FixityKind)fx; io_size(io, &ce->n_records), io_size(io, &ce->pair_left_h_q16), io_size(io, &ce->pair_cond_h_q16);
        io_bool(io, &ce->settled), io_bool(io, &ce->has_paired_line); io_bytes(io, ce->is_op_sym, sizeof ce->is_op_sym), io_bytes(io, ce->is_arg_sym, sizeof ce->is_arg_sym);
        io_size(io, &ce->n_op_syms), io_size(io, &ce->n_arg_syms);
    }
    if (!io->out) bc_rebuild_masks(bc);
}
