/* codec.c: Zero-ASCII PortCodec, multi-codec BoundaryCodec, CutSR, and phi_fix canonicalizer.
 * Zero floats, zero signed types, zero fixed-width words, zero bare literals > 1, zero unary dials. */
#include "athena/codec.h"
#include "hold/hold.h"
#include <limits.h>
#include <stdlib.h>
#include <string.h>

enum : size_t {
    C_TWO = 1 << 1, C_THREE = C_TWO | 1, C_FOUR = C_TWO << 1, C_FIVE = C_FOUR | 1,
    C_EIGHT = CHAR_BIT, C_SIXTEEN = C_EIGHT << 1, C_BYTE = UCHAR_MAX + 1,
    CODEC_SENSORY_MIN_RUN = SPAN_PLACES, CODEC_BIN_WIN = SPAN_PLACES,
    CODEC_BIN_MIN_LEN = CHAR_BIT, CODEC_LOOKAHEAD_WINS = C_FOUR
};

static bool has_two_distinct(const unsigned char *buf, size_t len) {
    if (len < C_TWO) return false;
    size_t f = (size_t)buf[0];
    for (size_t i = 1; i < len; i++) if ((size_t)buf[i] != f) return true;
    return false;
}
static size_t entropy_q16_words(const size_t *buf, size_t len) {
    if (len < C_TWO) return 0;
    size_t cnt[C_BYTE] = {0}, extra = 0, lt = hold_lg(len);
    for (size_t i = 0; i < len; i++) { if (buf[i] < C_BYTE) cnt[buf[i]]++; else extra++; }
    unsigned __int128 s = extra ? (unsigned __int128)extra * (lt - hold_lg(extra)) : 0;
    for (size_t b = 0; b < C_BYTE; b++) if (cnt[b]) s += (unsigned __int128)cnt[b] * (lt - hold_lg(cnt[b]));
    return (size_t)(s / len);
}
static size_t entropy_q16_bytes(const unsigned char *buf, size_t len) {
    if (len < C_TWO) return 0;
    size_t cnt[C_BYTE] = {0}, lt = hold_lg(len);
    for (size_t i = 0; i < len; i++) cnt[(size_t)buf[i]]++;
    unsigned __int128 s = 0;
    for (size_t b = 0; b < C_BYTE; b++) if (cnt[b]) s += (unsigned __int128)cnt[b] * (lt - hold_lg(cnt[b]));
    return (size_t)(s / len);
}
static void push_span(PortCodecSpans *out, size_t start, size_t len, CodecKind kind) {
    if (!len) return;
    if (kind == CODEC_SENSORY) out->sensory_bytes += len;
    else if (kind == CODEC_BINARY) out->binary_bytes += len;
    else out->symbolic_bytes += len;
    if (out->n && out->span[out->n - 1].kind == kind && out->span[out->n - 1].start + out->span[out->n - 1].len == start) {
        out->span[out->n - 1].len += len; return;
    }
    out->span = room_for(out->span, &out->cap, out->n + 1, sizeof *out->span);
    out->span[out->n++] = (CodecSpan){.start = start, .len = len, .kind = kind};
}
void port_codec_spans_free(PortCodecSpans *cs) { if (cs) { free(cs->span); *cs = (PortCodecSpans){0}; } }

typedef struct { size_t h1_q16, uniq, mode_cnt, adj_same, osc_planes; } WinStats;
static WinStats window_stats(const unsigned char *buf, size_t len) {
    WinStats st = {0};
    if (!len) return st;
    size_t cnt[C_BYTE] = {0}, ones[C_EIGHT] = {0}, lt = hold_lg(len);
    for (size_t i = 0; i < len; i++) {
        size_t b = (size_t)buf[i];
        cnt[b]++;
        if (i && (size_t)buf[i] == (size_t)buf[i - 1]) st.adj_same++;
        for (size_t k = 0; k < C_EIGHT; k++) if ((b >> k) & 1) ones[k]++;
    }
    unsigned __int128 s = 0;
    for (size_t b = 0; b < C_BYTE; b++) {
        if (!cnt[b]) continue;
        st.uniq++;
        if (cnt[b] > st.mode_cnt) st.mode_cnt = cnt[b];
        s += (unsigned __int128)cnt[b] * (lt - hold_lg(cnt[b]));
    }
    st.h1_q16 = len > 1 ? (size_t)(s / len) : 0;
    size_t min_osc = (len >> C_FOUR) ? (len >> C_FOUR) : 1;
    for (size_t k = 0; k < C_EIGHT; k++) if (ones[k] >= min_osc && len >= ones[k] + min_osc) st.osc_planes++;
    return st;
}
static bool win_is_dense_binary(WinStats st, size_t len) {
    size_t h5 = C_FIVE << HOLD_FRACTION, h45 = (C_FOUR << HOLD_FRACTION) + ((size_t)1 << (HOLD_FRACTION - 1));
    return len >= CODEC_BIN_MIN_LEN && ((st.h1_q16 >= h5 && (st.uniq << 1) >= len) || (st.osc_planes == C_EIGHT && st.uniq * C_THREE >= len * C_TWO && st.h1_q16 >= h45));
}
static bool win_is_clean_symbolic(WinStats st, size_t len) {
    size_t h475 = (C_FOUR << HOLD_FRACTION) + ((C_THREE << HOLD_FRACTION) >> C_TWO);
    return len >= CODEC_BIN_WIN && st.h1_q16 < h475 && (st.uniq << 1) < len && (st.adj_same << 1) < len;
}
static void emit_non_sensory_gap(const unsigned char *buf, size_t g0, size_t g1, PortCodecSpans *out) {
    size_t pos = g0; bool in_bin = false;
    while (pos < g1) {
        size_t rem = g1 - pos, wlen = rem < CODEC_BIN_WIN ? rem : CODEC_BIN_WIN;
        WinStats st = window_stats(buf + pos, wlen);
        if (in_bin) {
            if (win_is_clean_symbolic(st, wlen)) in_bin = false, push_span(out, pos, wlen, CODEC_SYMBOLIC);
            else push_span(out, pos, wlen, CODEC_BINARY);
        } else {
            bool bin = win_is_dense_binary(st, wlen);
            if (!bin && wlen >= CODEC_BIN_MIN_LEN && (st.mode_cnt << 1) >= wlen && (st.adj_same << C_TWO) >= wlen)
                for (size_t k = 1; k <= CODEC_LOOKAHEAD_WINS && pos + k * CODEC_BIN_WIN < g1 && !bin; k++) {
                    size_t np = pos + k * CODEC_BIN_WIN, nl = g1 - np < CODEC_BIN_WIN ? g1 - np : CODEC_BIN_WIN;
                    if (win_is_dense_binary(window_stats(buf + np, nl), nl)) bin = true;
                }
            if (bin) in_bin = true, push_span(out, pos, wlen, CODEC_BINARY);
            else push_span(out, pos, wlen, CODEC_SYMBOLIC);
        }
        pos += wlen;
    }
}
static size_t discover_sensory_frame_end(const unsigned char *buf, size_t bulk, const PortCodecConfig *cfg) {
    size_t hits[C_BYTE] = {0}, i = 0, runs = 0;
    while (i < bulk) {
        if (!port_codec_is_sensory_byte((size_t)buf[i], cfg)) { i++; continue; }
        size_t rs = i;
        while (i < bulk && port_codec_is_sensory_byte((size_t)buf[i], cfg)) i++;
        if (i - rs < CODEC_SENSORY_MIN_RUN || !has_two_distinct(buf + rs, i - rs)) continue;
        runs++;
        if (i < bulk && !port_codec_is_sensory_byte((size_t)buf[i], cfg)) {
            hits[(size_t)buf[i]] += C_TWO;
            if (i + 1 < bulk && !port_codec_is_sensory_byte((size_t)buf[i + 1], cfg)) hits[(size_t)buf[i + 1]]++;
        }
    }
    if (!runs) return NONE;
    size_t best = NONE, bc = 0;
    for (size_t b = 0; b < C_BYTE; b++) if (hits[b] > bc) best = b, bc = hits[b];
    return (runs == 1 && best != NONE && bc < C_TWO) ? NONE : best;
}
void port_codec_segment(const unsigned char *buf, size_t bulk, const PortCodecConfig *cfg, PortCodecSpans *out) {
    if (!out) return;
    *out = (PortCodecSpans){0};
    if (!buf || !bulk) return;
    if (!cfg || !cfg->sight || !cfg->kinds) { emit_non_sensory_gap(buf, 0, bulk, out); return; }
    size_t fe = discover_sensory_frame_end(buf, bulk, cfg), gap = 0, i = 0;
    while (i < bulk) {
        if (!port_codec_is_sensory_byte((size_t)buf[i], cfg)) { i++; continue; }
        size_t rs = i;
        while (i < bulk && port_codec_is_sensory_byte((size_t)buf[i], cfg)) i++;
        size_t re = i;
        if (re - rs < CODEC_SENSORY_MIN_RUN || !has_two_distinct(buf + rs, re - rs)) continue;
        bool lok = !rs || (fe != NONE && (size_t)buf[rs - 1] == fe) || (!port_codec_is_sensory_byte((size_t)buf[rs - 1], cfg) && (rs == 1 || (fe != NONE && (size_t)buf[rs - C_TWO] == fe)));
        bool rok = re == bulk || (fe != NONE && (size_t)buf[re] == fe) || (re + 1 < bulk && fe != NONE && (size_t)buf[re + 1] == fe) || (rs && re < bulk && (size_t)buf[re] == (size_t)buf[rs - 1]);
        if (!lok && !rok) continue;
        size_t fs = rs, f_e = re;
        if (rs > gap && !port_codec_is_sensory_byte((size_t)buf[rs - 1], cfg) && (fe == NONE || (size_t)buf[rs - 1] != fe) && (rs == 1 || (fe != NONE && (size_t)buf[rs - C_TWO] == fe))) fs = rs - 1;
        if (f_e + 1 < bulk && !port_codec_is_sensory_byte((size_t)buf[f_e], cfg) && fe != NONE && (size_t)buf[f_e] != fe && (size_t)buf[f_e + 1] == fe) f_e++;
        if (f_e < bulk && fe != NONE && (size_t)buf[f_e] == fe) f_e++;
        if (fs > gap) emit_non_sensory_gap(buf, gap, fs, out);
        push_span(out, fs, f_e - fs, CODEC_SENSORY);
        i = gap = f_e;
    }
    if (gap < bulk) emit_non_sensory_gap(buf, gap, bulk, out);
}
bool port_codec_lane_has_structure(const unsigned char *buf, size_t len) {
    if (!buf || len < C_FOUR) return false;
    size_t scan = len < (C_BYTE << C_TWO) ? len : (C_BYTE << C_TWO), uniq = 0, cues = 0, compact = 0;
    size_t cnt[C_BYTE] = {0}, edge[C_BYTE] = {0}, sadj[C_BYTE] = {0}, ldiv[C_BYTE] = {0}, rdiv[C_BYTE] = {0};
    if (entropy_q16_bytes(buf, scan) >= (C_FIVE << HOLD_FRACTION)) return false;
    for (size_t i = 0; i < scan; i++) {
        size_t b = (size_t)buf[i];
        if (!cnt[b]++) uniq++;
        if (i && (size_t)buf[i] == (size_t)buf[i - 1]) sadj[b]++;
        if (!i || i + 1 == scan) edge[b]++;
    }
    if (uniq < C_THREE) return false;
    for (size_t b = 0; b < C_BYTE; b++) {
        if (cnt[b] < C_TWO || sadj[b] || edge[b] > (cnt[b] >> 1)) continue;
        unsigned char ls[C_BYTE] = {0}, rs[C_BYTE] = {0};
        for (size_t i = 1; i + 1 < scan; i++) if ((size_t)buf[i] == b) {
            size_t lb = (size_t)buf[i - 1], rb = (size_t)buf[i + 1];
            if (lb != b && !ls[lb]) ls[lb] = 1, ldiv[b]++;
            if (rb != b && !rs[rb]) rs[rb] = 1, rdiv[b]++;
        }
        if (ldiv[b] >= C_TWO && rdiv[b] >= C_TWO) cues++;
    }
    if (cues >= C_TWO && uniq <= (C_BYTE >> 1)) return true;
    for (size_t i = 0; i + C_THREE < scan; i++) {
        size_t b = (size_t)buf[i];
        if (cnt[b] >= C_THREE && !sadj[b] && ldiv[b] >= C_TWO && rdiv[b] >= C_TWO) compact++;
    }
    return compact >= C_THREE && uniq <= C_SIXTEEN + C_EIGHT;
}
unsigned char *port_codec_pack_non_sensory(const unsigned char *buf, const PortCodecSpans *cs, size_t *len_out) {
    if (len_out) *len_out = 0;
    if (!buf || !cs || !(cs->symbolic_bytes + cs->binary_bytes)) return NULL;
    size_t tot = cs->symbolic_bytes + cs->binary_bytes, at = 0;
    unsigned char *out = malloc(tot + 1);
    if (!out) refuse("a non-sensory codec buffer");
    for (size_t i = 0; i < cs->n; i++) if (cs->span[i].kind != CODEC_SENSORY)
        memcpy(out + at, buf + cs->span[i].start, cs->span[i].len), at += cs->span[i].len;
    out[at] = 0;
    if (len_out) *len_out = at;
    return out;
}

/* ---- BoundaryCodec, CutSR, phi_fix ---------------------------------------------------------- */
static bool bc_eq(const size_t *a, size_t al, const size_t *b, size_t bl) { return al == bl && (!al || !memcmp(a, b, al * sizeof *a)); }
static size_t bc_find(const size_t *buf, size_t len, const size_t *pat, size_t plen, size_t from) {
    if (!plen || from + plen > len) return NONE;
    for (size_t i = from; i + plen <= len; i++) if (bc_eq(buf + i, plen, pat, plen)) return i;
    return NONE;
}
static size_t bc_find_top(const size_t *buf, size_t len, const size_t *pat, size_t plen, size_t ob, size_t cb, bool right) {
    if (!plen || plen > len) return NONE;
    size_t d = 0, hit = NONE;
    for (size_t i = 0; i < len; i++) {
        if (!d && i + plen <= len && bc_eq(buf + i, plen, pat, plen)) { hit = i; if (!right) return hit; }
        if (ob != NONE && buf[i] == ob) d++;
        else if (cb != NONE && buf[i] == cb && d) d--;
    }
    return hit;
}
static void bc_mark_cue(BoundaryCodec *bc, const CodecEntry *ce) {
    if (ce->rec_sep < C_BYTE) bc->byte_is_cue[ce->rec_sep] = true;
    if (ce->bind_sym < C_BYTE) bc->byte_is_cue[ce->bind_sym] = true;
    if (ce->open_br < C_BYTE) bc->byte_is_cue[ce->open_br] = true;
    if (ce->close_br < C_BYTE) bc->byte_is_cue[ce->close_br] = true;
    for (size_t i = 0; i < ce->n_arg_sep; i++) if (ce->arg_sep[i] < C_BYTE) bc->byte_is_cue[ce->arg_sep[i]] = true;
    for (size_t i = 0; i < ce->n_trig; i++) if (!ce->trig[i].paired_line)
        for (size_t k = 0; k < ce->trig[i].len; k++) if (ce->trig[i].bytes[k] != ce->tok_sep && ce->trig[i].bytes[k] < C_BYTE) bc->byte_is_cue[ce->trig[i].bytes[k]] = true;
}
void boundary_codec_init(BoundaryCodec *bc) {
    if (!bc) return;
    memset(bc, 0, sizeof *bc);
    bc->primary_rec_sep = bc->primary_tok_sep = bc->cut.codec_id = bc->cut.trig_idx = bc->cut.trig_end = NONE;
}
void boundary_codec_reset_cut(BoundaryCodec *bc) {
    if (!bc) return;
    bc->cut.state = CUT_IDLE, bc->cut.codec_id = bc->cut.trig_idx = bc->cut.trig_end = NONE, bc->cut.open_is_paired = false;
}
bool boundary_codec_is_cue(const BoundaryCodec *bc, size_t sym) { return bc && sym < C_BYTE && bc->byte_is_cue[sym]; }
static bool has_trig(const CodecEntry *ce, const size_t *tb, size_t tl, bool p) {
    for (size_t i = 0; i < ce->n_trig; i++) if (ce->trig[i].paired_line == p && bc_eq(ce->trig[i].bytes, ce->trig[i].len, tb, tl)) return true;
    return false;
}
size_t boundary_codec_register(BoundaryCodec *bc, size_t rsep, size_t tsep, size_t bsym, size_t ob, size_t cb,
                               const size_t *tb, size_t tlen, bool paired, FixityKind fix) {
    if (!bc) return NONE;
    size_t tl = tlen > BC_MAX_SPAN ? BC_MAX_SPAN : tlen;
    for (size_t i = 0; i < bc->n_codecs; i++) {
        CodecEntry *ce = &bc->codec[i];
        if (ce->rec_sep == rsep && ce->tok_sep == tsep && ce->bind_sym == bsym && ce->open_br == ob && ce->close_br == cb &&
            ce->has_paired_line == paired && (!tl || has_trig(ce, tb, tl, paired))) {
            if (fix != FIX_NONE && ce->fixity == FIX_NONE) ce->fixity = fix;
            return i;
        }
    }
    if (bc->n_codecs >= BC_MAX_CODECS) return NONE;
    size_t id = bc->n_codecs++;
    CodecEntry *ce = &bc->codec[id];
    memset(ce, 0, sizeof *ce);
    ce->id = id, ce->rec_sep = rsep, ce->tok_sep = tsep, ce->bind_sym = bsym, ce->open_br = ob, ce->close_br = cb;
    ce->turn_sym = NONE, ce->fixity = fix, ce->has_paired_line = paired;
    if (tl && tb) memcpy(ce->trig[ce->n_trig].bytes, tb, tl * sizeof *tb), ce->trig[ce->n_trig].len = tl, ce->trig[ce->n_trig++].paired_line = paired;
    if (bc->primary_rec_sep == NONE && rsep != NONE) bc->primary_rec_sep = rsep;
    if (bc->primary_tok_sep == NONE && tsep != NONE) bc->primary_tok_sep = tsep;
    bc_mark_cue(bc, ce);
    return id;
}
static void trim_ws(const size_t *buf, size_t len, size_t tsep, size_t *s_out, size_t *e_out) {
    size_t s = 0, e = len;
    if (tsep != NONE) { while (s < e && buf[s] == tsep) s++; while (e > s && buf[e - 1] == tsep) e--; }
    *s_out = s, *e_out = e;
}
static bool balanced_pair_hint(const size_t *buf, size_t len, size_t *ob, size_t *cb, const bool *iso, const bool *isc, size_t K) {
    if (!iso || !isc) return false;
    for (size_t i = 0; i < len; i++) {
        size_t o = buf[i];
        if (o >= K || !iso[o]) continue;
        for (size_t j = i + 1, d = 1; j < len; j++) {
            if (buf[j] == o) d++;
            else if (buf[j] < K && isc[buf[j]] && !--d) { *ob = o, *cb = buf[j]; return true; }
        }
    }
    return false;
}
static bool discover_pair_dist(const size_t *const *recs, const size_t *lens, size_t n_recs, size_t *ob, size_t *cb) {
    size_t oc[C_BYTE] = {0}, fp[C_BYTE], lp[C_BYTE] = {0};
    for (size_t b = 0; b < C_BYTE; b++) fp[b] = NONE;
    for (size_t r = 0; r < n_recs; r++) {
        size_t seen[C_BYTE] = {0};
        for (size_t i = 0; i < lens[r]; i++) if (recs[r][i] < C_BYTE) {
            size_t x = recs[r][i]; seen[x]++;
            if (fp[x] == NONE || i < fp[x]) fp[x] = i;
            if (i > lp[x]) lp[x] = i;
        }
        for (size_t b = 0; b < C_BYTE; b++) if (seen[b] == 1) oc[b]++;
    }
    size_t bo = NONE, bc = NONE, bh = 0;
    for (size_t o = 0; o < C_BYTE; o++) if (oc[o] >= C_TWO)
        for (size_t c = 0; c < C_BYTE; c++) if (c != o && oc[c] >= C_TWO && fp[o] != NONE && lp[c] > fp[o]) {
            size_t ok = 0; bool bad = false;
            for (size_t r = 0; r < n_recs && !bad; r++) {
                size_t d = 0, saw = 0;
                for (size_t i = 0; i < lens[r]; i++) {
                    if (recs[r][i] == o) d++, saw++;
                    else if (recs[r][i] == c) { if (!d) { bad = true; break; } d--, saw++; }
                }
                if (d) bad = true;
                else if (saw >= C_TWO) ok++;
            }
            if (!bad && ok >= C_TWO && ok * C_FOUR >= n_recs * C_THREE && ok > bh) {
                bool nested = false, has_edge = false, has_inner_only = false;
                size_t in_only[C_BYTE] = {0}, out_seen[C_BYTE] = {0};
                for (size_t r = 0; r < n_recs; r++) {
                    size_t len = lens[r], d = 0, md = 0;
                    if (len && (recs[r][0] == o || recs[r][len - 1] == c)) has_edge = true;
                    bool ri[C_BYTE] = {0}, ro[C_BYTE] = {0};
                    for (size_t i = 0; i < len; i++) {
                        size_t x = recs[r][i];
                        if (x == o) { d++; if (d > md) md = d; continue; }
                        if (x == c) { if (d) d--; continue; }
                        if (x < C_BYTE) {
                            if (d) {
                                bool adj_br = (i && recs[r][i - 1] == o) || (i + 1 < len && recs[r][i + 1] == c);
                                bool self_adj = (i && recs[r][i - 1] == x) || (i + 1 < len && recs[r][i + 1] == x);
                                if (!adj_br && !self_adj) ri[x] = true;
                            } else ro[x] = true;
                        }
                    }
                    if (md >= C_TWO) nested = true;
                    for (size_t x = 0; x < C_BYTE; x++) { if (ri[x]) in_only[x]++; if (ro[x]) out_seen[x]++; }
                }
                for (size_t x = 0; x < C_BYTE && !has_inner_only; x++) if (in_only[x] >= C_TWO && !out_seen[x]) has_inner_only = true;
                if (nested || has_edge || has_inner_only)
                    for (size_t r = 0; r < n_recs; r++) {
                        size_t po = bc_find(recs[r], lens[r], &o, 1, 0), pc = po == NONE ? NONE : bc_find(recs[r], lens[r], &c, 1, po + 1);
                        if (pc != NONE && pc > po + 1) { bo = o, bc = c, bh = ok; break; }
                    }
            }
        }
    if (bo != NONE) { *ob = bo, *cb = bc; return true; }
    return false;
}
static size_t discover_trigger_span(const size_t *const *recs, const size_t *lens, size_t n_recs,
                                    size_t rsep, size_t tsep, size_t ob, size_t cb, size_t *trig_out) {
    if (n_recs < C_TWO) return 0;
    size_t rc[C_BYTE] = {0}, oc[C_BYTE] = {0}, ec[C_BYTE] = {0}, sa[C_BYTE] = {0}, ll[C_BYTE] = {0}, rl[C_BYTE] = {0}, ld[C_BYTE] = {0}, rd[C_BYTE] = {0};
    for (size_t r = 0; r < n_recs; r++) {
        size_t cr[C_BYTE] = {0}, lp[C_BYTE] = {0}, d = 0, len = lens[r];
        for (size_t i = 0; i < len; i++) {
            size_t x = recs[r][i];
            if (ob != NONE && x == ob) { d++; continue; }
            if (cb != NONE && x == cb) { if (d) d--; continue; }
            if (d || x >= C_BYTE || x == tsep) continue;
            cr[x]++, lp[x] = i;
            if (!i || i + 1 == len) ec[x]++;
            if (i && recs[r][i - 1] == x) sa[x]++;
        }
        for (size_t x = 0; x < C_BYTE; x++) if (cr[x]) {
            rc[x]++;
            if (cr[x] == 1) oc[x]++, ll[x] += lp[x], rl[x] += len > lp[x] + 1 ? len - lp[x] - 1 : 0;
        }
    }
    size_t bx = NONE, bsc = 0;
    for (size_t x = 0; x < C_BYTE; x++) {
        if (rc[x] < C_TWO || oc[x] * C_FOUR < rc[x] * C_THREE || ec[x] || sa[x] || ll[x] < rl[x]) continue;
        bool ls[C_BYTE] = {0}, rs[C_BYTE] = {0};
        size_t l3_hit = 0, l3_tot = 0, l3_h[C_FOUR] = {0};
        for (size_t r = 0; r < n_recs; r++) {
            size_t p = bc_find_top(recs[r], lens[r], &x, 1, ob, cb, true);
            if (p == NONE || !p || p + 1 >= lens[r]) continue;
            size_t lb = recs[r][p - 1], rb = recs[r][p + 1];
            if (lb == tsep && p >= C_TWO) lb = recs[r][p - C_TWO];
            if (rb == tsep && p + C_TWO < lens[r]) rb = recs[r][p + C_TWO];
            if (lb < C_BYTE && !ls[lb]) ls[lb] = true, ld[x]++;
            if (rb < C_BYTE && !rs[rb]) rs[rb] = true, rd[x]++;
            size_t h = 1;
            for (size_t k = 0; k < p; k++) h = (h * (C_BYTE + 1)) ^ (recs[r][k] + 1);
            bool dup = false;
            for (size_t q = 0; q < l3_hit && !dup; q++) if (l3_h[q] == h) dup = true;
            if (!dup && l3_hit < C_FOUR) l3_h[l3_hit++] = h;
            l3_tot++;
        }
        if ((ld[x] < C_TWO && !(l3_hit >= C_TWO && l3_tot >= C_TWO)) || rd[x] < C_TWO) continue;
        size_t sc = oc[x] * (ll[x] / oc[x] + 1) * C_SIXTEEN / (rl[x] / oc[x] + 1);
        if (sc > bsc) bsc = sc, bx = x;
    }
    if (bx == NONE) return 0;
    size_t tmp[BC_MAX_SPAN], lpos = C_EIGHT, rpos = C_EIGHT + 1, ah = oc[bx];
    tmp[lpos] = bx;
    /* Stop trigger extension at open_br, close_br, and rec_sep so ") -> " trims cleanly to " -> "! */
    while (rpos < BC_MAX_SPAN) {
        size_t fc[C_BYTE] = {0}, tot = 0;
        for (size_t r = 0; r < n_recs; r++) {
            size_t p = bc_find_top(recs[r], lens[r], &bx, 1, ob, cb, true), off = p == NONE ? NONE : p + (rpos - lpos);
            if (off != NONE && off < lens[r] && recs[r][off] < C_BYTE) fc[recs[r][off]]++, tot++;
        }
        size_t m = NONE, mc = 0;
        for (size_t b = 0; b < C_BYTE; b++) if (fc[b] > mc) m = b, mc = fc[b];
        if (m == NONE || m == ob || m == cb || m == rsep || tot * C_FOUR < ah * C_THREE || mc * C_SIXTEEN < tot * (C_SIXTEEN - 1)) break;
        tmp[rpos++] = m;
    }
    while (lpos > 0) {
        size_t fc[C_BYTE] = {0}, tot = 0, sl = C_EIGHT - lpos + 1;
        for (size_t r = 0; r < n_recs; r++) {
            size_t p = bc_find_top(recs[r], lens[r], &bx, 1, ob, cb, true);
            if (p != NONE && p >= sl && recs[r][p - sl] < C_BYTE) fc[recs[r][p - sl]]++, tot++;
        }
        size_t m = NONE, mc = 0;
        for (size_t b = 0; b < C_BYTE; b++) if (fc[b] > mc) m = b, mc = fc[b];
        if (m == NONE || m == ob || m == cb || m == rsep || tot * C_FOUR < ah * C_THREE || mc * C_SIXTEEN < tot * (C_SIXTEEN - 1)) break;
        tmp[--lpos] = m;
    }
    size_t ol = rpos - lpos;
    memcpy(trig_out, tmp + lpos, ol * sizeof *trig_out);
    return ol;
}
static void learn_roles(CodecEntry *ce, const size_t *const *lhs, const size_t *llens, size_t n) {
    memset(ce->is_op_sym, 0, sizeof ce->is_op_sym), memset(ce->is_arg_sym, 0, sizeof ce->is_arg_sym);
    ce->n_op_syms = ce->n_arg_syms = 0;
    size_t cnt[C_BYTE] = {0}, edge[C_BYTE] = {0}, sa[C_BYTE] = {0}, rc[C_BYTE] = {0}, mt[C_BYTE] = {0};
    for (size_t r = 0; r < n; r++) {
        const size_t *b = lhs[r]; size_t len = llens[r]; bool seen[C_BYTE] = {0};
        for (size_t i = 0; i < len; i++) {
            size_t x = b[i]; bool is_as = false;
            if (x >= C_BYTE || x == ce->tok_sep || x == ce->open_br || x == ce->close_br) continue;
            for (size_t a = 0; a < ce->n_arg_sep; a++) if (ce->arg_sep[a] == x) is_as = true;
            if (is_as) continue;
            cnt[x]++;
            if (!seen[x]) seen[x] = true, rc[x]++;
            if (i && b[i - 1] == x) sa[x]++;
            if (!i || i + 1 == len || b[i - 1] == ce->open_br || b[i + 1] == ce->close_br) edge[x]++;
            else if (ce->tok_sep != NONE && b[i - 1] == ce->tok_sep && b[i + 1] == ce->tok_sep) mt[x]++;
            else if (b[i - 1] == ce->tok_sep || b[i + 1] == ce->tok_sep) edge[x]++;
        }
    }
    for (size_t x = 0; x < C_BYTE; x++) if (cnt[x]) {
        if ((!edge[x] && !sa[x] && rc[x] >= C_TWO) || (mt[x] >= C_TWO && !edge[x])) ce->is_op_sym[x] = true, ce->n_op_syms++;
        else ce->is_arg_sym[x] = true, ce->n_arg_syms++;
    }
}
void boundary_codec_discover(BoundaryCodec *bc, const size_t *const *recs, const size_t *lens, size_t n_recs,
                             size_t rsep, size_t tsep, size_t bsym, const bool *iso, const bool *isc, size_t K) {
    if (!bc || !recs || !lens || n_recs < C_TWO) return;
    size_t ob = NONE, cb = NONE, trig[BC_MAX_SPAN];
    for (size_t r = 0; r < n_recs && ob == NONE; r++) (void)balanced_pair_hint(recs[r], lens[r], &ob, &cb, iso, isc, K);
    if (ob == NONE) (void)discover_pair_dist(recs, lens, n_recs, &ob, &cb);
    size_t tlen = discover_trigger_span(recs, lens, n_recs, rsep, tsep, ob, cb, trig);
    if (!tlen) return;
    size_t id = boundary_codec_register(bc, rsep, tsep, bsym, ob, cb, trig, tlen, false, FIX_NONE);
    if (id == NONE) return;
    CodecEntry *ce = &bc->codec[id];
    ce->n_records = n_recs, ce->settled = true;
    const size_t **lhs = nought(n_recs, sizeof *lhs);
    size_t *llens = nought(n_recs, sizeof *llens), nl = 0, as_cnt[C_BYTE] = {0}, br_r = 0, post_c = 0;
    for (size_t r = 0; r < n_recs; r++) {
        size_t p = bc_find_top(recs[r], lens[r], trig, tlen, ob, cb, true);
        if (p == NONE || !p) continue;
        lhs[nl] = recs[r], llens[nl] = p;
        size_t po = ob != NONE ? bc_find(recs[r], p, &ob, 1, 0) : NONE, pc = (cb != NONE && po != NONE) ? bc_find(recs[r], p, &cb, 1, po + 1) : NONE;
        if (po != NONE && pc != NONE && po > 0 && pc > po + 1) {
            br_r++;
            for (size_t i = po + 1; i < pc; i++) if (recs[r][i] < C_BYTE && recs[r][i] != tsep) as_cnt[recs[r][i]]++;
        } else if (tsep != NONE) {
            size_t s0 = 0, e0 = p, nt = 0, ls = 0, le = 0; trim_ws(recs[r], p, tsep, &s0, &e0);
            for (size_t i = s0; i < e0; ) {
                while (i < e0 && recs[r][i] == tsep) i++;
                if (i >= e0) break;
                ls = i; while (i < e0 && recs[r][i] != tsep) i++; le = i, nt++;
            }
            if (nt >= C_THREE && le > ls + 1) post_c++;
        }
        nl++;
    }
    if (nl && br_r * C_TWO >= nl) {
        ce->fixity = FIX_PREFIX;
        for (size_t x = 0; x < C_BYTE && ce->n_arg_sep < BC_MAX_ARG_SEP; x++) {
            if (as_cnt[x] < br_r || as_cnt[x] > br_r * C_TWO) continue;
            bool inside = true;
            for (size_t r = 0; r < nl && inside; r++) {
                size_t po = bc_find(lhs[r], llens[r], &ob, 1, 0), pc = po == NONE ? NONE : bc_find(lhs[r], llens[r], &cb, 1, po + 1);
                if (po != NONE && pc != NONE && (lhs[r][po + 1] == x || lhs[r][pc - 1] == x)) inside = false;
            }
            if (inside) ce->arg_sep[ce->n_arg_sep++] = x;
        }
    } else if (bsym != NONE) ce->fixity = FIX_REGISTER;
    else if (nl && post_c * C_TWO >= nl) ce->fixity = FIX_POSTFIX;
    else if (nl) ce->fixity = FIX_INFIX;
    if (nl) learn_roles(ce, lhs, llens, nl);
    bc_mark_cue(bc, ce), free(lhs), free(llens);
}
void boundary_codec_discover_paired(BoundaryCodec *bc, const size_t *const *prevs, const size_t *plens,
                                    const size_t *const *recs, const size_t *lens, size_t n_pairs,
                                    size_t rsep, size_t tsep, const bool *iso, const bool *isc, size_t K) {
    if (!bc || rsep == NONE || n_pairs < C_TWO) return;
    size_t ob = NONE, cb = NONE;
    const size_t **fprev = nought(n_pairs, sizeof *fprev); size_t *fplen = nought(n_pairs, sizeof *fplen), nf = 0;
    for (size_t r = 0; r < n_pairs; r++) if (plens[r] >= C_THREE && lens[r] >= 1 && lens[r] * C_TWO <= plens[r])
        fprev[nf] = prevs[r], fplen[nf] = plens[r], nf++;
    for (size_t r = 0; r < nf && ob == NONE; r++) (void)balanced_pair_hint(fprev[r], fplen[r], &ob, &cb, iso, isc, K);
    if (ob == NONE && nf >= C_TWO) (void)discover_pair_dist(fprev, fplen, nf, &ob, &cb);
    free(fprev), free(fplen);
    size_t pairs = 0, short_r = 0, dup_l = 0, det_ok = 0, rbuf[C_BYTE * C_TWO], rn = 0;
    for (size_t r = 0; r < n_pairs; r++) {
        size_t l0 = plens[r], l1 = lens[r];
        if (l0 < C_THREE || !l1 || l1 > l0) continue;
        bool has_br = ob != NONE && cb != NONE && bc_find(prevs[r], l0, &ob, 1, 0) != NONE && bc_find(prevs[r], l0, &cb, 1, 0) != NONE;
        bool has_sp = tsep != NONE && bc_find(prevs[r], l0, &tsep, 1, 0) != NONE;
        if (!has_br && !has_sp) continue;
        pairs++;
        if (l1 * C_TWO <= l0) short_r++;
        for (size_t j = 0; j < l1 && rn < C_BYTE * C_TWO; j++) rbuf[rn++] = recs[r][j];
        for (size_t q = 0; q < r; q++) if (bc_eq(prevs[r], l0, prevs[q], plens[q])) {
            dup_l++; if (bc_eq(recs[r], l1, recs[q], lens[q])) det_ok++; break;
        }
    }
    if (pairs < C_TWO || short_r * C_FOUR < pairs * C_THREE || (dup_l && det_ok < dup_l)) return;
    size_t hr = entropy_q16_words(rbuf, rn);
    if (hr < ((size_t)1 << (HOLD_FRACTION - 1))) return;
    size_t id = boundary_codec_register(bc, rsep, tsep, NONE, ob, cb, &rsep, 1, true, FIX_PREFIX);
    if (id == NONE) return;
    CodecEntry *ce = &bc->codec[id];
    ce->pair_left_h_q16 = hr, ce->pair_cond_h_q16 = 0, ce->n_records = pairs, ce->settled = true;
    /* Discover arg_sep inside paired-line LHS calls (e.g. "add(2,7)"). */
    if (ob != NONE && cb != NONE) {
        size_t as_cnt[C_BYTE] = {0}, br_r = 0;
        for (size_t r = 0; r < n_pairs; r++) {
            size_t po = bc_find(prevs[r], plens[r], &ob, 1, 0), pc = po == NONE ? NONE : bc_find(prevs[r], plens[r], &cb, 1, po + 1);
            if (po != NONE && pc != NONE && po > 0 && pc > po + 1) {
                br_r++;
                for (size_t i = po + 1; i < pc; i++) if (prevs[r][i] < C_BYTE && prevs[r][i] != tsep) as_cnt[prevs[r][i]]++;
            }
        }
        for (size_t x = 0; x < C_BYTE && ce->n_arg_sep < BC_MAX_ARG_SEP; x++) {
            if (as_cnt[x] < br_r || as_cnt[x] > br_r * C_TWO) continue;
            bool inside = true;
            for (size_t r = 0; r < n_pairs && inside; r++) {
                size_t po = bc_find(prevs[r], plens[r], &ob, 1, 0), pc = po == NONE ? NONE : bc_find(prevs[r], plens[r], &cb, 1, po + 1);
                if (po != NONE && pc != NONE && (prevs[r][po + 1] == x || prevs[r][pc - 1] == x)) inside = false;
            }
            if (inside) ce->arg_sep[ce->n_arg_sep++] = x;
        }
    }
    bc_mark_cue(bc, ce);
}

CutSRState cut_sr_classify(const BoundaryCodec *bc, const size_t *prev, size_t plen, const size_t *buf, size_t len,
                           size_t *cout, size_t *tout, size_t *tpout, size_t *roout) {
    if (cout) *cout = NONE; if (tout) *tout = NONE; if (tpout) *tpout = NONE; if (roout) *roout = NONE;
    if (!bc || (!len && !plen)) return CUT_IDLE;
    size_t best_c = NONE, best_t = NONE, best_p = NONE, best_l = 0;
    for (size_t c = 0; c < bc->n_codecs; c++) {
        const CodecEntry *ce = &bc->codec[c];
        if (!ce->settled || ce->has_paired_line) continue;
        for (size_t t = 0; t < ce->n_trig; t++) {
            const TriggerSpan *tr = &ce->trig[t];
            if (tr->paired_line || !tr->len || tr->len > len) continue;
            size_t p = bc_find_top(buf, len, tr->bytes, tr->len, ce->open_br, ce->close_br, true);
            if (p != NONE && p && tr->len > best_l) best_c = c, best_t = t, best_p = p, best_l = tr->len;
        }
    }
    if (best_c != NONE) {
        size_t ro = best_p + best_l;
        if (cout) *cout = best_c; if (tout) *tout = best_t; if (tpout) *tpout = best_p; if (roout) *roout = ro;
        if (ro >= len) return CUT_OPEN_TRIG;
        return (bc->codec[best_c].rec_sep != NONE && buf[len - 1] == bc->codec[best_c].rec_sep) ? CUT_CLOSED : CUT_RESP;
    }
    if (plen) for (size_t c = 0; c < bc->n_codecs; c++) {
        const CodecEntry *ce = &bc->codec[c];
        if (!ce->settled || !ce->has_paired_line) continue;
        bool ok = (ce->open_br != NONE && ce->close_br != NONE && bc_find(prev, plen, &ce->open_br, 1, 0) != NONE && bc_find(prev, plen, &ce->close_br, 1, 0) != NONE)
               || (ce->tok_sep != NONE && bc_find(prev, plen, &ce->tok_sep, 1, 0) != NONE);
        if (!ok) continue;
        if (cout) *cout = c; if (tout) *tout = 0; if (tpout) *tpout = plen; if (roout) *roout = 0;
        if (!len) return CUT_OPEN_TRIG;
        return (ce->rec_sep != NONE && buf[len - 1] == ce->rec_sep) ? CUT_CLOSED : CUT_RESP;
    }
    for (size_t c = 0; c < bc->n_codecs; c++) {
        const CodecEntry *ce = &bc->codec[c];
        if (!ce->settled) continue;
        if (ce->open_br != NONE && ce->close_br != NONE && bc_find(buf, len, &ce->open_br, 1, 0) != NONE && bc_find(buf, len, &ce->close_br, 1, 0) != NONE)
            { if (cout) *cout = c; return CUT_INCOMPLETE; }
        for (size_t i = 1; i + 1 < len; i++) if (buf[i] < C_BYTE && ce->is_op_sym[buf[i]]) { if (cout) *cout = c; return CUT_INCOMPLETE; }
    }
    return CUT_STIM;
}
void cut_sr_record_outcome(CutSRMachine *cm, bool was_open, bool ans) {
    if (!cm) return;
    if (was_open) { if (ans) cm->open_ev.carried++; else cm->open_ev.missed++; }
    else { if (ans) cm->echo_ev.missed++; else cm->echo_ev.carried++; }
}
size_t cut_sr_echo_damp_q16(const CutSRMachine *cm) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    if (!cm || cm->state != CUT_OPEN_TRIG) return one;
    size_t damp = (size_t)(((unsigned __int128)one * (cm->open_ev.missed + 1)) / (cm->open_ev.carried + cm->open_ev.missed + C_TWO));
    return damp ? damp : 1;
}

static size_t cf_alloc(CallForest *out, FixityKind fix, size_t cid, size_t par, size_t dep) {
    if (out->n_frames >= BC_MAX_FRAMES) return NONE;
    size_t id = out->n_frames++;
    CallFrame *f = &out->frame[id];
    memset(f, 0, sizeof *f);
    for (size_t i = 0; i < BC_MAX_ARGS; i++) f->arg_frame[i] = NONE;
    f->fixity = fix, f->codec_id = cid, f->parent = par, f->depth = dep, f->trig_pos = f->resp_off = NONE;
    return id;
}
static void strip_parens(const size_t *buf, size_t *s, size_t *e, size_t ob, size_t cb) {
    if (ob == NONE || cb == NONE) return;
    while (*e > *s + 1 && buf[*s] == ob && buf[*e - 1] == cb) {
        size_t d = 0; bool ok = true;
        for (size_t i = *s; i < *e; i++) {
            if (buf[i] == ob) d++;
            else if (buf[i] == cb && (!d || (!--d && i + 1 < *e))) { ok = false; break; }
        }
        if (ok && !d) (*s)++, (*e)--; else break;
    }
}
static size_t parse_expr(const CodecEntry *ce, const size_t *buf, size_t s, size_t e, size_t par, size_t dep, CallForest *out) {
    if (s >= e || dep >= BC_MAX_FRAMES) return NONE;
    size_t ds = 0, de = e - s;
    trim_ws(buf + s, de, ce->tok_sep, &ds, &de), s += ds, e = s + (de - ds);
    strip_parens(buf, &s, &e, ce->open_br, ce->close_br);
    ds = 0, de = e - s, trim_ws(buf + s, de, ce->tok_sep, &ds, &de), s += ds, e = s + (de - ds);
    if (s >= e) return NONE;
    if (ce->open_br != NONE && ce->close_br != NONE && buf[e - 1] == ce->close_br) {
        size_t po = NONE;
        for (size_t i = s + 1; i < e; i++) if (buf[i] == ce->open_br) { po = i; break; }
        bool match_end = false;
        if (po != NONE) for (size_t i = po, d = 0; i < e; i++) {
            if (buf[i] == ce->open_br) d++;
            else if (buf[i] == ce->close_br && !--d) { match_end = (i + 1 == e); break; }
        }
        if (match_end) {
            size_t id = cf_alloc(out, FIX_PREFIX, ce->id, par, dep);
            if (id == NONE) return NONE;
            size_t os = 0, oe = po - s; trim_ws(buf + s, oe, ce->tok_sep, &os, &oe);
            out->frame[id].op = (BcSpan){s + os, oe - os};
            for (size_t cur = po + 1, lim = e - 1, bd = 0, i = cur; i <= lim; i++) {
                bool is_s = i == lim;
                if (!is_s && !bd) {
                    for (size_t a = 0; a < ce->n_arg_sep; a++) if (buf[i] == ce->arg_sep[a]) is_s = true;
                    if (!ce->n_arg_sep && ce->tok_sep != NONE && buf[i] == ce->tok_sep) is_s = true;
                }
                if (!is_s) { if (buf[i] == ce->open_br) bd++; else if (buf[i] == ce->close_br && bd) bd--; continue; }
                if (i > cur && out->frame[id].n_args < BC_MAX_ARGS) {
                    size_t as = 0, ae = i - cur; trim_ws(buf + cur, ae, ce->tok_sep, &as, &ae);
                    if (ae > as) {
                        size_t ai = out->frame[id].n_args++;
                        out->frame[id].args[ai] = (BcSpan){cur + as, ae - as};
                        out->frame[id].arg_frame[ai] = parse_expr(ce, buf, cur + as, cur + ae, id, dep + 1, out);
                    }
                }
                cur = i + 1;
            }
            return id;
        }
    }
    size_t op_p = NONE, bd = 0;
    for (size_t i = s + 1; i + 1 < e; i++) {
        if (ce->open_br != NONE && buf[i] == ce->open_br) { bd++; continue; }
        if (ce->close_br != NONE && buf[i] == ce->close_br) { if (bd) bd--; continue; }
        if (!bd && buf[i] < C_BYTE && ce->is_op_sym[buf[i]] && buf[i] != ce->tok_sep) op_p = i;
    }
    if (op_p != NONE) {
        size_t id = cf_alloc(out, FIX_INFIX, ce->id, par, dep);
        if (id == NONE) return NONE;
        size_t ls = 0, le = op_p - s, rs = 0, re = e - (op_p + 1);
        trim_ws(buf + s, le, ce->tok_sep, &ls, &le), trim_ws(buf + op_p + 1, re, ce->tok_sep, &rs, &re);
        out->frame[id].op = (BcSpan){op_p, 1}, out->frame[id].n_args = C_TWO;
        out->frame[id].args[0] = (BcSpan){s + ls, le - ls}, out->frame[id].args[1] = (BcSpan){op_p + 1 + rs, re - rs};
        out->frame[id].arg_frame[0] = parse_expr(ce, buf, s + ls, s + le, id, dep + 1, out);
        out->frame[id].arg_frame[1] = parse_expr(ce, buf, op_p + 1 + rs, op_p + 1 + re, id, dep + 1, out);
        return id;
    }
    if (ce->tok_sep != NONE) {
        BcSpan tok[BC_MAX_ARGS]; size_t nt = 0;
        for (size_t i = s; i < e && nt < BC_MAX_ARGS; ) {
            while (i < e && buf[i] == ce->tok_sep) i++;
            if (i >= e) break;
            size_t ts = i; while (i < e && buf[i] != ce->tok_sep) i++;
            tok[nt++] = (BcSpan){ts, i - ts};
        }
        if (nt >= C_THREE) {
            bool inf = (nt == C_THREE && ce->fixity == FIX_INFIX);
            size_t id = cf_alloc(out, inf ? FIX_INFIX : FIX_POSTFIX, ce->id, par, dep);
            if (id == NONE) return NONE;
            out->frame[id].op = inf ? tok[1] : tok[nt - 1];
            if (inf) out->frame[id].args[0] = tok[0], out->frame[id].args[1] = tok[C_TWO], out->frame[id].n_args = C_TWO;
            else for (size_t k = 0; k + 1 < nt && k < BC_MAX_ARGS; k++) out->frame[id].args[k] = tok[k], out->frame[id].n_args++;
            return id;
        }
    }
    return NONE;
}
bool boundary_codec_parse_fixity(const BoundaryCodec *bc, const size_t *prev, size_t plen,
                                 const size_t *buf, size_t len, size_t hint, CallForest *out) {
    if (!bc || !out) return false;
    memset(out, 0, sizeof *out), out->root = NONE;
    size_t cid = NONE, tid = NONE, tpos = NONE, roff = NONE;
    CutSRState st = cut_sr_classify(bc, prev, plen, buf, len, &cid, &tid, &tpos, &roff);
    out->cut_state = st;
    if (hint != NONE && hint < bc->n_codecs) {
        cid = hint;
        const CodecEntry *hc = &bc->codec[cid];
        if (hc->has_paired_line) {
            if (!plen) return false;
            tpos = plen, roff = 0, tid = 0, st = !len ? CUT_OPEN_TRIG : CUT_RESP;
        } else {
            bool matched = false;
            for (size_t t = 0; t < hc->n_trig && !matched; t++) {
                size_t p = bc_find_top(buf, len, hc->trig[t].bytes, hc->trig[t].len, hc->open_br, hc->close_br, true);
                if (p != NONE && p) { tpos = p, roff = p + hc->trig[t].len, tid = t, st = roff >= len ? CUT_OPEN_TRIG : CUT_RESP, matched = true; }
            }
            if (!matched) return false;
        }
        out->cut_state = st;
    }
    if (cid == NONE || cid >= bc->n_codecs || st == CUT_IDLE || st == CUT_STIM) return false;
    const CodecEntry *ce = &bc->codec[cid];
    const size_t *lhs = ce->has_paired_line ? prev : buf;
    size_t llen = ce->has_paired_line ? plen : (tpos != NONE ? tpos : len);
    const size_t *rhs = ce->has_paired_line ? buf : (roff != NONE && roff < len ? buf + roff : NULL);
    size_t rlen = ce->has_paired_line ? len : (roff != NONE && roff < len ? len - roff : 0), rs = 0, re = 0;
    if (rhs && rlen && ce->rec_sep != NONE && rhs[rlen - 1] == ce->rec_sep) rlen--;
    if (rhs && rlen) trim_ws(rhs, rlen, ce->tok_sep, &rs, &re);
    size_t root = parse_expr(ce, lhs, 0, llen, NONE, 0, out);
    if (root == NONE) return false;
    CallFrame *rf = &out->frame[root];
    rf->trig_idx = tid, rf->trig_pos = tpos, rf->resp_off = roff, rf->open_trig = (st == CUT_OPEN_TRIG);
    if (ce->has_paired_line) rf->fixity = FIX_PAIRED_LINE;
    if (rhs && re > rs) rf->outs[0] = (BcSpan){(ce->has_paired_line ? 0 : roff) + rs, re - rs}, rf->n_outs = 1;
    out->root = root;
    return true;
}
void boundary_codec_io(Io *io, BoundaryCodec *bc) {
    io_word(io, "bcodec");
    io_size(io, &bc->n_codecs);
    if (bc->n_codecs > BC_MAX_CODECS) refuse("too many codecs");
    io_size(io, &bc->primary_rec_sep), io_size(io, &bc->primary_tok_sep);
    io_bytes(io, bc->byte_is_cue, sizeof bc->byte_is_cue);
    io_size(io, &bc->total_records);
    size_t cs = (size_t)bc->cut.state; io_size(io, &cs); bc->cut.state = (CutSRState)cs;
    io_size(io, &bc->cut.codec_id), io_size(io, &bc->cut.trig_idx), io_size(io, &bc->cut.trig_end);
    io_bool(io, &bc->cut.open_is_paired);
    io_size(io, &bc->cut.open_ev.carried), io_size(io, &bc->cut.open_ev.missed);
    io_size(io, &bc->cut.echo_ev.carried), io_size(io, &bc->cut.echo_ev.missed);
    for (size_t i = 0; i < bc->n_codecs; i++) {
        CodecEntry *ce = &bc->codec[i];
        io_size(io, &ce->id), io_size(io, &ce->rec_sep), io_size(io, &ce->tok_sep), io_size(io, &ce->n_arg_sep);
        if (ce->n_arg_sep > BC_MAX_ARG_SEP) refuse("too many arg_sep");
        io_bytes(io, ce->arg_sep, sizeof ce->arg_sep);
        io_size(io, &ce->bind_sym), io_size(io, &ce->open_br), io_size(io, &ce->close_br), io_size(io, &ce->turn_sym);
        io_size(io, &ce->n_trig);
        if (ce->n_trig > BC_MAX_TRIG) refuse("too many triggers");
        for (size_t t = 0; t < ce->n_trig; t++) {
            TriggerSpan *tr = &ce->trig[t]; io_size(io, &tr->len);
            if (tr->len > BC_MAX_SPAN) refuse("trigger too long");
            io_bytes(io, tr->bytes, tr->len * sizeof *tr->bytes);
            io_bool(io, &tr->paired_line), io_bool(io, &tr->is_echo);
            io_size(io, &tr->open_hits), io_size(io, &tr->total_hits);
        }
        size_t fx = (size_t)ce->fixity; io_size(io, &fx); ce->fixity = (FixityKind)fx;
        io_size(io, &ce->n_records), io_size(io, &ce->pair_left_h_q16), io_size(io, &ce->pair_cond_h_q16);
        io_bool(io, &ce->settled), io_bool(io, &ce->has_paired_line);
        io_bytes(io, ce->is_op_sym, sizeof ce->is_op_sym), io_bytes(io, ce->is_arg_sym, sizeof ce->is_arg_sym);
        io_size(io, &ce->n_op_syms), io_size(io, &ce->n_arg_syms);
    }
}
