/* codec.c: Strict PortCodec exterior boundary router (codec.h).
 * Zero floats, zero signed types, zero fixed-width types, zero unary dials. */
#include "athena/codec.h"

#include <limits.h>
#include <stdlib.h>
#include <string.h>

enum : size_t {
    C_TWO = 1 << 1,
    C_THREE = C_TWO | 1,
    C_FOUR = C_TWO << 1,
    CODEC_SENSORY_MIN_RUN = SPAN_PLACES,
    CODEC_BIN_WIN = SPAN_PLACES,
    CODEC_BIN_MIN_LEN = CHAR_BIT,
    CODEC_BAD_SHIFT = C_TWO,
    CODEC_ELF_LEN = C_FOUR,
    CODEC_UTF8_HIGH = (size_t)1 << (CHAR_BIT - 1),
    CODEC_UTF8_CONT_MASK = CODEC_UTF8_HIGH | (CODEC_UTF8_HIGH >> 1),
    CODEC_UTF8_CONT_VAL = CODEC_UTF8_HIGH,
    CODEC_UTF8_LEAD2_MIN = CODEC_UTF8_CONT_MASK | C_TWO,
    CODEC_UTF8_LEAD2_MAX = ((size_t)1 << CHAR_BIT) - 1 - (size_t)' ',
    CODEC_UTF8_LEAD3_MIN = CODEC_UTF8_CONT_MASK | (CODEC_UTF8_HIGH >> C_TWO),
    CODEC_UTF8_LEAD3_MAX = ((size_t)1 << CHAR_BIT) - 1 - (CHAR_BIT << 1),
    CODEC_UTF8_LEAD4_MIN = CODEC_UTF8_LEAD3_MAX + 1,
    CODEC_UTF8_LEAD4_MAX = CODEC_UTF8_LEAD4_MIN | C_FOUR,
    CODEC_UTF8_E0_MIN_B1 = CODEC_UTF8_HIGH | (CODEC_UTF8_HIGH >> C_TWO),
    CODEC_UTF8_SURR_B0 = CODEC_UTF8_LEAD3_MAX - C_TWO,
    CODEC_UTF8_F0_MIN_B1 = CODEC_UTF8_HIGH | (CODEC_UTF8_HIGH >> C_THREE),
    CODEC_ASCII_DEL = (size_t)'~' + 1
};

static bool is_line_end(unsigned char b) {
    return (size_t)b == (size_t)'\n' || (size_t)b == (size_t)'\r';
}

static bool is_clean_ascii_ctl(unsigned char b) {
    return (size_t)b == (size_t)'\t' || (size_t)b == (size_t)'\n' || (size_t)b == (size_t)'\r';
}

static bool is_utf8_cont(unsigned char b) {
    return ((size_t)b & CODEC_UTF8_CONT_MASK) == CODEC_UTF8_CONT_VAL;
}

static bool has_elf_magic(const unsigned char *buf, size_t len) {
    return len >= CODEC_ELF_LEN &&
           (size_t)buf[0] == CODEC_ASCII_DEL &&
           (size_t)buf[1] == (size_t)'E' &&
           (size_t)buf[C_TWO] == (size_t)'L' &&
           (size_t)buf[C_THREE] == (size_t)'F';
}

/* Validate one UTF-8 character or clean ASCII printable byte at buf[pos..end).
 * Returns byte length consumed (1..4) if valid, or 0 if non-printable / invalid UTF-8. */
static size_t valid_utf8_step(const unsigned char *buf, size_t pos, size_t end) {
    unsigned char b0 = buf[pos];
    if ((size_t)b0 < CODEC_UTF8_HIGH) {
        if ((size_t)b0 >= (size_t)' ' && (size_t)b0 < CODEC_ASCII_DEL) return 1;
        return is_clean_ascii_ctl(b0) ? 1 : 0;
    }
    if ((size_t)b0 >= CODEC_UTF8_LEAD2_MIN && (size_t)b0 <= CODEC_UTF8_LEAD2_MAX) {
        if (pos + C_TWO <= end && is_utf8_cont(buf[pos + 1])) return C_TWO;
        return 0;
    }
    if ((size_t)b0 >= CODEC_UTF8_LEAD3_MIN && (size_t)b0 <= CODEC_UTF8_LEAD3_MAX) {
        if (pos + C_THREE <= end && is_utf8_cont(buf[pos + 1]) && is_utf8_cont(buf[pos + C_TWO])) {
            unsigned char b1 = buf[pos + 1];
            if ((size_t)b0 == CODEC_UTF8_LEAD3_MIN && (size_t)b1 < CODEC_UTF8_E0_MIN_B1) return 0;
            if ((size_t)b0 == CODEC_UTF8_SURR_B0 && (size_t)b1 >= CODEC_UTF8_E0_MIN_B1) return 0;
            return C_THREE;
        }
        return 0;
    }
    if ((size_t)b0 >= CODEC_UTF8_LEAD4_MIN && (size_t)b0 <= CODEC_UTF8_LEAD4_MAX) {
        if (pos + C_FOUR <= end && is_utf8_cont(buf[pos + 1]) && is_utf8_cont(buf[pos + C_TWO]) && is_utf8_cont(buf[pos + C_THREE])) {
            unsigned char b1 = buf[pos + 1];
            if ((size_t)b0 == CODEC_UTF8_LEAD4_MIN && (size_t)b1 < CODEC_UTF8_F0_MIN_B1) return 0;
            if ((size_t)b0 == CODEC_UTF8_LEAD4_MAX && (size_t)b1 >= CODEC_UTF8_F0_MIN_B1) return 0;
            return C_FOUR;
        }
        return 0;
    }
    return 0;
}

static size_t count_bad_bytes(const unsigned char *buf, size_t len) {
    size_t bad = 0, i = 0;
    while (i < len) {
        size_t step = valid_utf8_step(buf, i, len);
        if (step) i += step;
        else bad++, i++;
    }
    return bad;
}

static bool has_two_distinct(const unsigned char *buf, size_t len) {
    if (len < C_TWO) return false;
    size_t first = (size_t)buf[0];
    for (size_t i = 1; i < len; i++)
        if ((size_t)buf[i] != first) return true;
    return false;
}

static void push_span(PortCodecSpans *out, size_t start, size_t len, CodecKind kind) {
    if (!len) return;
    if (kind == CODEC_SENSORY) out->sensory_bytes += len;
    else if (kind == CODEC_BINARY) out->binary_bytes += len;
    else out->symbolic_bytes += len;
    if (out->n && out->span[out->n - 1].kind == kind &&
        out->span[out->n - 1].start + out->span[out->n - 1].len == start) {
        out->span[out->n - 1].len += len;
        return;
    }
    out->span = room_for(out->span, &out->cap, out->n + 1, sizeof *out->span);
    out->span[out->n++] = (CodecSpan){.start = start, .len = len, .kind = kind};
}

void port_codec_spans_free(PortCodecSpans *cs) {
    if (!cs) return;
    free(cs->span);
    *cs = (PortCodecSpans){0};
}

bool port_codec_has_arith_cue(const unsigned char *buf, size_t len) {
    if (!buf) return false;
    for (size_t i = 0; i < len; i++)
        if (port_codec_is_arith_cue((size_t)buf[i])) return true;
    return false;
}

static bool is_sensory_run_real(const unsigned char *buf, size_t s, size_t e, size_t bulk, const PortCodecConfig *cfg) {
    if (e - s < CODEC_SENSORY_MIN_RUN) return false;
    if (!has_two_distinct(buf + s, e - s)) return false;
    /* Reject runs embedded inside raw binary/ELF bytes rather than framed by text/newlines/edges. */
    size_t left_ctx = s > 0 ? s - 1 : 0;
    if (s > 0 && is_line_end(buf[left_ctx])) {
        /* Clean line boundary before run. */
    } else if (s > 0 && !port_codec_is_sensory_byte((size_t)buf[left_ctx], cfg)) {
        bool valid_label = (s == 1 || is_line_end(buf[s - C_TWO]));
        if (!valid_label && !valid_utf8_step(buf, left_ctx, s)) return false;
    }
    if (e < bulk && !is_line_end(buf[e]) && !valid_utf8_step(buf, e, bulk)) return false;
    return true;
}

static void emit_non_sensory_gap(const unsigned char *buf, size_t g0, size_t g1, PortCodecSpans *out) {
    size_t pos = g0;
    bool in_elf = false;
    while (pos < g1) {
        size_t rem = g1 - pos;
        size_t wlen = rem < CODEC_BIN_WIN ? rem : CODEC_BIN_WIN;
        if (in_elf) {
            /* Stay CODEC_BINARY until a full clean UTF-8 printable window re-appears. */
            if (wlen >= CODEC_BIN_WIN && !count_bad_bytes(buf + pos, wlen)) {
                in_elf = false;
                push_span(out, pos, wlen, CODEC_SYMBOLIC);
                pos += wlen;
            } else {
                push_span(out, pos, wlen, CODEC_BINARY);
                pos += wlen;
            }
            continue;
        }
        /* Scan forward for ELF magic within this window. */
        size_t elf_at = NONE;
        for (size_t i = pos; i + CODEC_ELF_LEN <= g1 && i < pos + wlen; i++) {
            if (has_elf_magic(buf + i, g1 - i)) {
                elf_at = i;
                break;
            }
        }
        if (elf_at != NONE) {
            if (elf_at > pos) {
                size_t pre = elf_at - pos;
                size_t bad = count_bad_bytes(buf + pos, pre);
                CodecKind pk = (pre >= CODEC_BIN_MIN_LEN && (bad << CODEC_BAD_SHIFT) >= pre) ? CODEC_BINARY : CODEC_SYMBOLIC;
                push_span(out, pos, pre, pk);
            }
            in_elf = true;
            size_t elen = g1 - elf_at < CODEC_BIN_WIN ? g1 - elf_at : CODEC_BIN_WIN;
            push_span(out, elf_at, elen, CODEC_BINARY);
            pos = elf_at + elen;
            continue;
        }
        size_t bad = count_bad_bytes(buf + pos, wlen);
        CodecKind kind = (wlen >= CODEC_BIN_MIN_LEN && (bad << CODEC_BAD_SHIFT) >= wlen) ? CODEC_BINARY : CODEC_SYMBOLIC;
        push_span(out, pos, wlen, kind);
        pos += wlen;
    }
}

CodecKind port_codec_classify_span(const unsigned char *buf, size_t len, const PortCodecConfig *cfg) {
    if (!buf || !len) return CODEC_SYMBOLIC;
    if (has_elf_magic(buf, len)) return CODEC_BINARY;
    if (cfg && cfg->sight && cfg->kinds && len >= CODEC_SENSORY_MIN_RUN) {
        size_t sens = 0;
        for (size_t i = 0; i < len; i++)
            if (port_codec_is_sensory_byte((size_t)buf[i], cfg)) sens++;
        if (sens >= CODEC_SENSORY_MIN_RUN && ((sens << CODEC_BAD_SHIFT) >= len * (CODEC_BAD_SHIFT + 1)) &&
            has_two_distinct(buf, len))
            return CODEC_SENSORY;
    }
    if (len >= CODEC_BIN_MIN_LEN) {
        size_t bad = count_bad_bytes(buf, len);
        if ((bad << CODEC_BAD_SHIFT) >= len) return CODEC_BINARY;
    }
    return CODEC_SYMBOLIC;
}

void port_codec_segment(const unsigned char *buf, size_t bulk, const PortCodecConfig *cfg, PortCodecSpans *out) {
    if (!out) return;
    *out = (PortCodecSpans){0};
    if (!buf || !bulk) return;
    if (!cfg || !cfg->sight || !cfg->kinds) {
        emit_non_sensory_gap(buf, 0, bulk, out);
        return;
    }
    size_t gap_start = 0, i = 0;
    while (i < bulk) {
        if (!port_codec_is_sensory_byte((size_t)buf[i], cfg)) {
            i++;
            continue;
        }
        size_t rs = i;
        while (i < bulk && port_codec_is_sensory_byte((size_t)buf[i], cfg)) i++;
        size_t re = i;
        if (!is_sensory_run_real(buf, rs, re, bulk, cfg)) continue;

        /* Include adjacent 1-byte label when framed at line start or buffer start. */
        size_t frame_s = rs;
        if (rs > gap_start && !is_line_end(buf[rs - 1]) &&
            (rs == 1 || is_line_end(buf[rs - C_TWO]))) {
            frame_s = rs - 1;
        }
        /* Include optional trailing 1-byte label before line ending (\n or \r\n). */
        size_t frame_e = re;
        if (frame_e + 1 < bulk && !is_line_end(buf[frame_e]) &&
            !port_codec_is_sensory_byte((size_t)buf[frame_e], cfg) &&
            is_line_end(buf[frame_e + 1])) {
            frame_e++;
        }
        /* Include immediately following line ending (\n or \r\n). */
        if (frame_e < bulk && (size_t)buf[frame_e] == (size_t)'\r' &&
            frame_e + 1 < bulk && (size_t)buf[frame_e + 1] == (size_t)'\n') {
            frame_e += C_TWO;
        } else if (frame_e < bulk && (size_t)buf[frame_e] == (size_t)'\n') {
            frame_e++;
        }
        if (frame_s > gap_start) emit_non_sensory_gap(buf, gap_start, frame_s, out);
        push_span(out, frame_s, frame_e - frame_s, CODEC_SENSORY);
        i = gap_start = frame_e;
    }
    if (gap_start < bulk) emit_non_sensory_gap(buf, gap_start, bulk, out);
}

unsigned char *port_codec_pack_kind(const unsigned char *buf, const PortCodecSpans *cs, CodecKind kind, size_t *len_out) {
    if (len_out) *len_out = 0;
    if (!buf || !cs) return NULL;
    size_t total = kind == CODEC_SENSORY ? cs->sensory_bytes
                 : kind == CODEC_BINARY ? cs->binary_bytes
                 : cs->symbolic_bytes;
    if (!total) return NULL;
    unsigned char *out = malloc(total + 1);
    if (!out) refuse("a codec buffer");
    size_t at = 0;
    for (size_t i = 0; i < cs->n; i++) {
        if (cs->span[i].kind != kind) continue;
        memcpy(out + at, buf + cs->span[i].start, cs->span[i].len);
        at += cs->span[i].len;
    }
    out[at] = 0;
    if (len_out) *len_out = at;
    return out;
}

unsigned char *port_codec_pack_non_sensory(const unsigned char *buf, const PortCodecSpans *cs, size_t *len_out) {
    if (len_out) *len_out = 0;
    if (!buf || !cs) return NULL;
    size_t total = cs->symbolic_bytes + cs->binary_bytes;
    if (!total) return NULL;
    unsigned char *out = malloc(total + 1);
    if (!out) refuse("a non-sensory codec buffer");
    size_t at = 0;
    for (size_t i = 0; i < cs->n; i++) {
        if (cs->span[i].kind == CODEC_SENSORY) continue;
        memcpy(out + at, buf + cs->span[i].start, cs->span[i].len);
        at += cs->span[i].len;
    }
    out[at] = 0;
    if (len_out) *len_out = at;
    return out;
}
