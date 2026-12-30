/* codec.h: Strict PortCodec exterior boundary router (Holonics v2 ScaleHolon).
 *
 * Classifies raw byte streams into three disjoint port codecs before any organ ingests them:
 *   - CODEC_SENSORY: native raster/acoustic turns (runs of >= 64 bytes in [first, first+kinds)
 *     with >= 2 distinct levels, plus their adjacent 1-byte label + newline framing).
 *     Routed strictly to Rings + Membrane; excluded from text L0 Simplex, Hold, Steps, CoupledJoint.
 *   - CODEC_BINARY: ELF binaries (\x7fELF) and high non-printable / invalid-UTF8 byte spans.
 *     Sets per-lane binary flags for CoupledJoint BitPlaneLaw without poisoning symbolic lanes.
 *   - CODEC_SYMBOLIC: clean UTF-8 text, prose, code, assembly, math, structured relations.
 *
 * Zero floats, zero signed types, zero fixed-width types, zero unary dials. */
#ifndef ATHENA_CODEC_H
#define ATHENA_CODEC_H

#include "number/number.h"
#include <stdbool.h>
#include <stddef.h>

typedef enum {
    CODEC_SYMBOLIC = 0,
    CODEC_SENSORY = 1,
    CODEC_BINARY = 2
} CodecKind;

typedef struct {
    size_t start;
    size_t len;
    CodecKind kind;
} CodecSpan;

typedef struct {
    size_t first;
    size_t kinds;
    bool sight;
} PortCodecConfig;

typedef struct {
    CodecSpan *span;
    size_t n;
    size_t cap;
    size_t sensory_bytes;
    size_t binary_bytes;
    size_t symbolic_bytes;
} PortCodecSpans;

void port_codec_spans_free(PortCodecSpans *cs);

/* Classify a standalone span (prompt/slice) into CODEC_SENSORY, CODEC_BINARY, or CODEC_SYMBOLIC. */
CodecKind port_codec_classify_span(const unsigned char *buf, size_t len, const PortCodecConfig *cfg);

/* Segment buf[0..bulk) into contiguous, non-overlapping, coalesced CodecSpan entries. */
void port_codec_segment(const unsigned char *buf, size_t bulk, const PortCodecConfig *cfg, PortCodecSpans *out);

/* Return true if sym is an arithmetic/equation delimiter that wakes Steps on a symbolic lane. */
static inline bool port_codec_is_arith_cue(size_t sym) {
    return sym == (size_t)'=' || sym == (size_t)'+' || sym == (size_t)'-' || sym == (size_t)'*';
}

/* Return true if byte sym lies in the configured sensory band [first, first + kinds). */
static inline bool port_codec_is_sensory_byte(size_t sym, const PortCodecConfig *cfg) {
    return cfg && cfg->sight && cfg->kinds && (sym - cfg->first < cfg->kinds);
}

/* Return true if buf[0..len) contains an arithmetic/equation delimiter. */
bool port_codec_has_arith_cue(const unsigned char *buf, size_t len);

/* Pack all spans matching `kind` into a newly allocated contiguous buffer (returns NULL if 0 bytes). */
unsigned char *port_codec_pack_kind(const unsigned char *buf, const PortCodecSpans *cs, CodecKind kind, size_t *len_out);

/* Pack all non-sensory spans (CODEC_SYMBOLIC | CODEC_BINARY) into a newly allocated buffer. */
unsigned char *port_codec_pack_non_sensory(const unsigned char *buf, const PortCodecSpans *cs, size_t *len_out);

#endif
