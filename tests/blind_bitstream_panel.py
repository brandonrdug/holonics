#!/usr/bin/env python3
"""Phase v5.3 6-Modality Blind Bit-Stream Evaluation Panel.

100% deterministic, zero-PRNG, zero-private-data, pure Python 3 stdlib only.
Exercises any `build/athena` binary through ONE single entry door:
    athena new <state> <card|card=here>
    athena hear <state> <file> <card|card=here>
    athena status <state> <card|card=here>
with ZERO modality flags, ZERO framing delimiters, and ZERO hints.

Modalities & Controls:
  1. 1-bit Cellular Automata:   ca_rule90 (32-bit, 16 KiB), ca_rule110 (64-bit, 16 KiB)
  2. 16-bit PCM Audio:          pcm16_audio (16-bit LE signed, period 32 -> transient -> 16, 16 KiB)
  3. 2D / 30fps Pixel Rasters:  raster_2d_video (16 frames x 32x32 8-bit grayscale, scene cut, 16 KiB)
  4. Raw x86-64 Machine Code:   raw_elf_code (synthesized aligned x86-64 or --elf-src .text, 16 KiB)
  5. Cryptanalytic + OTP Gate:  cipher_sigma1, cipher_vigenere (L=7), cipher_lfsr_byte,
                                cipher_lfsr_bit, otp_negative_control (16 KiB), otp_64k (64 KiB)
  6. Prose & Source Code:       prose_code (technical prose + C23 + Python, 16 KiB)
  7. Mixed Blind Stream:        mixed_blind_stream (all 6 modalities concatenated, 64 KiB)
  8. Throughput Benchmark:      --throughput-mib N (mixed multi-modality MiB/s vs --baseline-mibps)
"""

from __future__ import annotations

import argparse
import ast
from collections import Counter
from dataclasses import dataclass
import hashlib
import json
import math
import os
import re
import struct
import subprocess
import sys
import tempfile
import time
from typing import Callable, Dict, List, Optional, Sequence, Tuple


PANEL_VERSION = "v5.3"
KIB = 1024
MIB = 1024 * 1024
SINGLE_BYTES = 16 * KIB
LARGE_BYTES = 64 * KIB
DEFAULT_BASELINE_MIBPS = 2.36
DEFAULT_MAX_REGRESSION_PCT = 10.0

PLANES_FIELDS: Tuple[str, ...] = (
    "cells",
    "w_star",
    "delta",
    "arch_q16",
    "padic_q16",
    "i3_q16",
    "dh_q16",
    "deg_q16",
    "otp_refused",
)

VIGENERE_KEY: Tuple[int, ...] = (0x1D, 0x57, 0x91, 0xCB, 0x35, 0x73, 0xB3)
OTP_DOMAIN_TAG = b"holonics-v5.3-otp:"


# ---------------------------------------------------------------------------
# Pure-stdlib statistical & structural inspectors (zero randomness)
# ---------------------------------------------------------------------------

def shannon_entropy(seq: Sequence[int]) -> float:
    n = len(seq)
    if n == 0:
        return 0.0
    counts = Counter(seq)
    inv_n = 1.0 / n
    return -sum((c * inv_n) * math.log2(c * inv_n) for c in counts.values())


def bit_density(data: bytes) -> float:
    if not data:
        return 0.0
    ones = sum(b.bit_count() for b in data)
    return ones / (len(data) * 8)


def word_entropies(data: bytes) -> Dict[str, float]:
    n = len(data)
    p1 = bit_density(data)
    h1 = 0.0 if p1 <= 0.0 or p1 >= 1.0 else -(p1 * math.log2(p1) + (1.0 - p1) * math.log2(1.0 - p1))
    dibits = [((b >> s) & 0x3) for b in data for s in (0, 2, 4, 6)]
    nibbles = [x for b in data for x in (b & 0xF, b >> 4)]
    h2 = shannon_entropy(dibits)
    h4 = shannon_entropy(nibbles)
    h8 = shannon_entropy(data)
    u16 = struct.unpack(f"<{n // 2}H", data[: (n // 2) * 2]) if n >= 2 else ()
    h16 = shannon_entropy(u16)
    return {"h1": h1, "h2": h2, "h4": h4, "h8": h8, "h16": h16}


def archimedean_smoothness_u8(data: bytes, lag: int = 1) -> float:
    n = len(data)
    if n <= lag:
        return 0.0
    mean_abs = sum(abs(data[i] - data[i - lag]) for i in range(lag, n)) / (n - lag)
    uniform_mean = (256.0 * 256.0 - 1.0) / (3.0 * 256.0)
    return 1.0 - mean_abs / uniform_mean


def archimedean_smoothness_s16(data: bytes, lag: int = 1) -> float:
    ns = len(data) // 2
    if ns <= lag:
        return 0.0
    s16 = struct.unpack(f"<{ns}h", data[: ns * 2])
    mean_abs = sum(abs(s16[i] - s16[i - lag]) for i in range(lag, ns)) / (ns - lag)
    uniform_mean = (65536.0 * 65536.0 - 1.0) / (3.0 * 65536.0)
    return 1.0 - mean_abs / uniform_mean


def _v2_mod(x: int, bits: int) -> int:
    if x == 0:
        return bits
    return (x & -x).bit_length() - 1


def mean_v2_diff_u8(data: bytes, lag: int = 1) -> float:
    n = len(data)
    if n <= lag:
        return 0.0
    return sum(_v2_mod((data[i] - data[i - lag]) & 0xFF, 8) for i in range(lag, n)) / (n - lag)


def byte_coincidence(data: bytes, lag: int) -> float:
    n = len(data)
    if n <= lag:
        return 0.0
    return sum(1 for i in range(lag, n) if data[i] == data[i - lag]) / (n - lag)


def byte_diff_entropy(data: bytes, lag: int) -> float:
    n = len(data)
    if n <= lag:
        return 0.0
    return shannon_entropy([(data[i] - data[i - lag]) & 0xFF for i in range(lag, n)])


def xor_synergy_byte(data: bytes, d1: int, d2: int) -> Tuple[float, float, float]:
    start = max(d1, d2)
    n = len(data)
    if n <= start:
        return 0.0, 0.0, 0.0
    z = [data[t] ^ data[t - d1] ^ data[t - d2] for t in range(start, n)]
    eq_rate = sum(1 for v in z if v == 0) / len(z)
    h_xor = shannon_entropy(z)
    h8 = shannon_entropy(data)
    return eq_rate, h_xor, h8 - h_xor


def sliding_max_dh8(data: bytes, win: int = 4096) -> float:
    n = len(data)
    if n < 2 * win:
        half = n // 2
        return abs(shannon_entropy(data[:half]) - shannon_entropy(data[half:]))
    hs = [shannon_entropy(data[i : i + win]) for i in range(0, n - win + 1, win)]
    return max(abs(hs[i] - hs[i - 1]) for i in range(1, len(hs))) if len(hs) >= 2 else 0.0


def inspect_stream(data: bytes) -> Dict:
    ent = word_entropies(data)
    half = len(data) // 2
    dh8_half = abs(shannon_entropy(data[:half]) - shannon_entropy(data[half:]))
    ns = len(data) // 2
    u16 = struct.unpack(f"<{ns}H", data[: ns * 2]) if ns >= 2 else ()
    dh16_half = abs(shannon_entropy(u16[: ns // 2]) - shannon_entropy(u16[ns // 2 :])) if ns >= 4 else 0.0
    return {
        "n_bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "p1": round(bit_density(data), 5),
        "h1": round(ent["h1"], 5),
        "h2": round(ent["h2"], 5),
        "h4": round(ent["h4"], 5),
        "h8": round(ent["h8"], 5),
        "h16": round(ent["h16"], 5),
        "dh8_half": round(dh8_half, 5),
        "dh16_half": round(dh16_half, 5),
        "dh8_win4k": round(sliding_max_dh8(data, 4096), 5),
        "arch8_lag1": round(archimedean_smoothness_u8(data, 1), 5),
        "arch8_lag32": round(archimedean_smoothness_u8(data, 32), 5),
        "arch16_lag1": round(archimedean_smoothness_s16(data, 1), 5),
        "v2_u8_lag1": round(mean_v2_diff_u8(data, 1), 5),
        "v2_u8_lag4": round(mean_v2_diff_u8(data, 4), 5),
    }


# ---------------------------------------------------------------------------
# Deterministic zero-PRNG 6-modality stream generators
# ---------------------------------------------------------------------------

def _sha256_counter_stream(domain_tag: bytes, n_bytes: int) -> bytes:
    """Deterministic SHA-256 counter-mode keystream (little-endian 64-bit counter)."""
    out = bytearray()
    ctr = 0
    while len(out) < n_bytes:
        out.extend(hashlib.sha256(domain_tag + ctr.to_bytes(8, "little")).digest())
        ctr += 1
    return bytes(out[:n_bytes])


def gen_ca_rule90(n_bytes: int = SINGLE_BYTES, seed_mask: int = 0) -> bytes:
    """Modality 1a: 32-bit (4-byte) wide Rule 90 CA, raw packed bits (NO ASCII/delimiters).

    Note: On a pure cyclic ring of power-of-two width W=32, Rule 90 is nilpotent
    ((x + x^-1)^16 = 0 in F_2[x]/(x^32 - 1)) and dies to all-zeros in 16 steps.
    Using exact Rule 90 (s[i-1] ^ s[i+1]) on all 30 interior cells i=1..30 with a
    minimal 2-tap periodic seam twist (b0 = s[1]^s[31]^s[3], b31 = s[30]^s[0]^s[5])
    makes the F_2 transition matrix non-nilpotent (period > 4096), keeps 1-bit density
    at ~0.500, keeps 1..16-bit marginals flat, and preserves exact 3-body Rule 90 XOR
    synergy bit[k] = bit[k-31] ^ bit[k-33] across 30/32 cells at row stride 32 bits.
    """
    if n_bytes % 4 != 0:
        raise ValueError("ca_rule90 requires n_bytes divisible by 4")
    s = 0
    for b in (0, 5, 13, 21, 29):
        s |= 1 << b
    s ^= seed_mask & 0xFFFFFFFF
    if s == 0:
        s = 1
    gens = n_bytes // 4
    out = bytearray(n_bytes)
    pos = 0
    for _ in range(gens):
        out[pos] = s & 0xFF
        out[pos + 1] = (s >> 8) & 0xFF
        out[pos + 2] = (s >> 16) & 0xFF
        out[pos + 3] = (s >> 24) & 0xFF
        pos += 4
        # Interior cells i=1..30: ((s << 1) ^ (s >> 1)) masked to bits 1..30.
        interior = ((s << 1) ^ (s >> 1)) & 0x7FFFFFFE
        b0 = ((s >> 1) ^ (s >> 31) ^ (s >> 3)) & 1
        b31 = ((s >> 30) ^ s ^ (s >> 5)) & 1
        s = interior | b0 | (b31 << 31)
    return bytes(out)


def gen_ca_rule110(n_bytes: int = SINGLE_BYTES, defect_shift: int = 0) -> bytes:
    """Modality 1b: 64-bit (8-byte) wide cyclic Rule 110 ring, ether + glider defects."""
    if n_bytes % 8 != 0:
        raise ValueError("ca_rule110 requires n_bytes divisible by 8")
    ether = "00010011011111"
    pat = (ether * 5)[:64]
    bits0 = [int(c) for c in pat]
    for p in (0, 7, 19, 31, 42, 53):
        bits0[(p + defect_shift) & 63] ^= 1
    s = sum(b << i for i, b in enumerate(bits0))
    mask64 = (1 << 64) - 1
    gens = n_bytes // 8
    out = bytearray(n_bytes)
    pos = 0
    for _ in range(gens):
        out[pos : pos + 8] = s.to_bytes(8, "little")
        pos += 8
        # Bitwise Rule 110: f(l, c, r) = (c | r) ^ (l & c & r)
        # where l = bit (i-1) mod 64 = rotl(s, 1), r = bit (i+1) mod 64 = rotr(s, 1).
        left = ((s << 1) | (s >> 63)) & mask64
        right = ((s >> 1) | (s << 63)) & mask64
        s = (s | right) ^ (left & s & right)
    return bytes(out)


def gen_pcm16_audio(n_bytes: int = SINGLE_BYTES, phase_offset: int = 0) -> bytes:
    """Modality 2: 16-bit signed LE PCM synthetic audio with sharp regime shift.

    First half (4,096 samples at 16 KiB): smooth harmonic tone (period=32 samples = 64 B,
    fundamental + 2nd harmonic with gentle period-512 amplitude envelope).
    Second half (4,096 samples at 16 KiB): sharp transient/plosive attack shifting to
    a lower-amplitude crisp period=16 tone so both w_star=16, arch_q16 > padic_q16,
    and dh_q16 > 0 hold cleanly.
    """
    if n_bytes % 2 != 0:
        raise ValueError("pcm16_audio requires even n_bytes")
    total_samples = n_bytes // 2
    half = total_samples // 2
    two_pi = 2.0 * math.pi
    samples: List[int] = []
    for n in range(half):
        k = n + phase_offset
        env = 0.85 + 0.15 * math.sin(two_pi * k / 512.0)
        val = env * (
            18000.0 * math.sin(two_pi * k / 32.0)
            + 7000.0 * math.sin(2.0 * two_pi * k / 32.0)
        )
        iv = int(round(val))
        samples.append(-32768 if iv < -32768 else (32767 if iv > 32767 else iv))
    for n in range(total_samples - half):
        k = n + phase_offset
        plosive = 1.0 + 0.35 * math.exp(-n / 64.0)
        val = plosive * (
            11000.0 * math.sin(two_pi * k / 16.0)
            + 3500.0 * math.cos(2.0 * two_pi * k / 16.0)
        )
        iv = int(round(val))
        samples.append(-32768 if iv < -32768 else (32767 if iv > 32767 else iv))
    return struct.pack(f"<{total_samples}h", *samples)


def gen_raster_2d_video(n_bytes: int = SINGLE_BYTES, frame_offset: int = 0) -> bytes:
    """Modality 3: 32x32 8-bit grayscale multi-frame video rasters (NO 0..7 framing).

    First half of frames: smooth moving bright bar + 2D gradient shifting (+1, +1) px/frame.
    Second half of frames: sharp scene cut to smooth diagonal triangular ramp shifting
    (-1, +1) px/frame with odd intensity step (7) to stay strictly Archimedean while
    creating a strong scene-cut entropy shift dh_q16 > 0.
    """
    if n_bytes % 1024 != 0:
        raise ValueError("raster_2d_video requires n_bytes divisible by 1024 (32x32 frames)")
    n_frames = n_bytes // 1024
    cut = n_frames // 2
    two_pi = 2.0 * math.pi
    out = bytearray(n_bytes)
    pos = 0
    for f in range(n_frames):
        ff = f + frame_offset
        if f < cut:
            for y in range(32):
                sy = (y - ff) & 31
                bg_y = 40.0 * (0.5 + 0.5 * math.cos(two_pi * sy / 32.0))
                for x in range(32):
                    sx = (x - ff) & 31
                    bg_x = 40.0 * (0.5 + 0.5 * math.sin(two_pi * sx / 32.0))
                    dx = abs(sx - 12)
                    if dx > 16:
                        dx = 32 - dx
                    bar = 128.0 * math.exp(-(dx * dx) / 10.0)
                    px = int(round(32.0 + bg_x + bg_y + bar))
                    out[pos] = 16 if px < 16 else (248 if px > 248 else px)
                    pos += 1
        else:
            f2 = (f - cut) + frame_offset
            for y in range(32):
                sy = (y - f2) & 31
                for x in range(32):
                    sx = (x + f2) & 31
                    diag = (sx + sy) & 31
                    tri = diag if diag < 16 else (32 - diag)
                    out[pos] = 40 + tri * 7
                    pos += 1
    return bytes(out)


def extract_elf_text_slice(path: str, n_bytes: int = SINGLE_BYTES) -> Tuple[bytes, str]:
    """Extract deterministic `.text` slice from an ELF32/ELF64 file (or raw bytes fallback)."""
    with open(path, "rb") as f:
        blob = f.read()
    if not blob:
        raise ValueError(f"--elf-src file is empty: {path}")
    raw = blob
    source_desc = f"raw:{os.path.basename(path)}({len(blob)}B)"
    if len(blob) >= 64 and blob[:4] == b"\x7fELF":
        ei_class = blob[4]
        ei_data = blob[5]
        endian = "<" if ei_data == 1 else ">"
        if ei_class == 2 and len(blob) >= 64:
            e_shoff = struct.unpack_from(f"{endian}Q", blob, 40)[0]
            e_shentsize, e_shnum, e_shstrndx = struct.unpack_from(f"{endian}HHH", blob, 58)
            if e_shoff and e_shnum and e_shstrndx < e_shnum and e_shoff + e_shnum * e_shentsize <= len(blob):
                str_off = e_shoff + e_shstrndx * e_shentsize
                shstr_off, shstr_sz = struct.unpack_from(f"{endian}QQ", blob, str_off + 24)
                shstr = blob[shstr_off : shstr_off + shstr_sz]
                for idx in range(e_shnum):
                    off = e_shoff + idx * e_shentsize
                    sh_name = struct.unpack_from(f"{endian}I", blob, off)[0]
                    sh_offset, sh_size = struct.unpack_from(f"{endian}QQ", blob, off + 24)
                    end = shstr.find(b"\x00", sh_name)
                    name = shstr[sh_name : end if end != -1 else sh_name]
                    if name == b".text" and sh_size > 0 and sh_offset + sh_size <= len(blob):
                        raw = blob[sh_offset : sh_offset + sh_size]
                        source_desc = f"elf64:.text:{os.path.basename(path)}({sh_size}B)"
                        break
        elif ei_class == 1 and len(blob) >= 52:
            e_shoff = struct.unpack_from(f"{endian}I", blob, 32)[0]
            e_shentsize, e_shnum, e_shstrndx = struct.unpack_from(f"{endian}HHH", blob, 46)
            if e_shoff and e_shnum and e_shstrndx < e_shnum and e_shoff + e_shnum * e_shentsize <= len(blob):
                str_off = e_shoff + e_shstrndx * e_shentsize
                shstr_off, shstr_sz = struct.unpack_from(f"{endian}II", blob, str_off + 16)
                shstr = blob[shstr_off : shstr_off + shstr_sz]
                for idx in range(e_shnum):
                    off = e_shoff + idx * e_shentsize
                    sh_name = struct.unpack_from(f"{endian}I", blob, off)[0]
                    sh_offset, sh_size = struct.unpack_from(f"{endian}II", blob, off + 16)
                    end = shstr.find(b"\x00", sh_name)
                    name = shstr[sh_name : end if end != -1 else sh_name]
                    if name == b".text" and sh_size > 0 and sh_offset + sh_size <= len(blob):
                        raw = blob[sh_offset : sh_offset + sh_size]
                        source_desc = f"elf32:.text:{os.path.basename(path)}({sh_size}B)"
                        break
    if len(raw) >= n_bytes:
        return raw[:n_bytes], source_desc
    reps = (n_bytes + len(raw) - 1) // len(raw)
    return (raw * reps)[:n_bytes], source_desc


def gen_raw_elf_code(
    n_bytes: int = SINGLE_BYTES,
    elf_src: Optional[str] = None,
    fn_offset: int = 0,
) -> bytes:
    """Modality 4: Raw x86-64 machine code (varied 16/32/48-byte aligned functions)."""
    if elf_src:
        data, _ = extract_elf_text_slice(elf_src, n_bytes)
        return data
    out = bytearray()
    fn = fn_offset
    while len(out) < n_bytes:
        kind = fn & 3
        reg = fn & 7
        frame_sz = 0x10 * (1 + (fn & 3))
        modrm_rbp = 0x45 | (reg << 3)       # [rbp + disp8], rm=5 invariant
        modrm_alu = 0xC0 | (reg << 3)       # reg, rax (rm=0 -> low 3 bits == 0)
        modrm_rsp = 0x44 | (reg << 3)       # [rsp + disp8], rm=4 invariant
        disp1 = (0xF8 - 8 * (fn & 3)) & 0xFF
        disp2 = (0xF0 - 8 * ((fn + 1) & 3)) & 0xFF
        imm32 = (0x10 * ((fn * 7 + 3) & 0xFFFF)) & 0xFFFFFFFF
        rel32 = (0x10 * ((fn * 11 + 5) & 0xFFF)) & 0xFFFFFFFF
        op_alu = (0x01, 0x29, 0x31, 0x89)[fn & 3]
        rex = (0x48, 0x48, 0x49, 0x4C)[fn & 3]

        buf = bytearray()
        if kind == 0:  # 16-byte leaf helper
            buf.extend(bytes([0x55, 0x48, 0x89, 0xE5, rex, op_alu, modrm_alu]))
            buf.extend(b"\x48\x05" + struct.pack("<I", imm32))
            buf.extend(b"\x5D\xC3\x90")
        elif kind == 1:  # 32-byte stack frame + call wrapper
            buf.extend(bytes([0x55, 0x48, 0x89, 0xE5, 0x48, 0x83, 0xEC, frame_sz]))
            buf.extend(bytes([0x48, 0x89, modrm_rbp, disp1, rex, op_alu, modrm_alu]))
            buf.extend(bytes([0x48, 0x8B, modrm_rbp, disp2]))
            buf.extend(b"\xE8" + struct.pack("<I", rel32))
            buf.extend(bytes([0x48, 0x83, 0xC4, frame_sz, 0x5D, 0xC3]))
            while len(buf) < 32:
                buf.append(0x90)
        elif kind == 2:  # 32-byte shift-xor loop body
            buf.extend(bytes([0x55, 0x48, 0x89, 0xE5, 0x31, 0xC0]))
            buf.extend(b"\x48\x81\xC0" + struct.pack("<I", imm32))
            buf.extend(bytes([0x48, 0xC1, 0xE0, 0x04, 0x48, 0x31, modrm_alu]))
            buf.extend(bytes([0x48, 0x89, modrm_rsp, 0x24, 0x10 * (1 + (fn % 3))]))
            buf.extend(b"\x48\x83\xEA\x08\x75\xE8\x5D\xC3\x90")
        else:  # 48-byte dual-call + epilogue
            buf.extend(bytes([0x55, 0x48, 0x89, 0xE5, 0x48, 0x83, 0xEC, frame_sz]))
            buf.extend(bytes([0x48, 0x89, modrm_rbp, disp1, 0x48, 0x89, modrm_rbp, disp2]))
            buf.extend(b"\xE8" + struct.pack("<I", rel32))
            buf.extend(bytes([rex, op_alu, modrm_alu, 0x48, 0x05]) + struct.pack("<I", imm32))
            buf.extend(b"\xE8" + struct.pack("<I", (rel32 + 0x20) & 0xFFFFFFFF))
            buf.extend(bytes([0x48, 0x8B, modrm_rbp, disp1, 0xC9, 0xC3]))
            while len(buf) < 48:
                buf.append(0x90)
        out.extend(buf)
        fn += 1
    return bytes(out[:n_bytes])


_PROSE_SUBJECTS: Tuple[str, ...] = (
    "the dyadic tower", "each local cell", "an isolated observer", "every bit stream",
    "a continuous signal", "the discrete lattice", "this invariant gauge", "any finite window",
    "the ultrametric tree", "every causal trace", "the boundary plane", "a nested sequence",
    "the quotient ring", "each harmonic mode", "the residual counter", "a silent channel",
    "the aligned frame", "every paired register",
)
_PROSE_VERBS: Tuple[str, ...] = (
    "measures", "preserves", "separates", "resolves", "identifies", "balances",
    "compares", "detects", "tracks", "stabilizes", "bounds", "refines",
    "isolates", "compresses", "records", "verifies", "aligns",
)
_PROSE_OBJECTS: Tuple[str, ...] = (
    "local entropy deficits", "lagged mutual coincidences", "smooth sample differences",
    "power-of-two valuations", "three-body parity relations", "abrupt regime boundaries",
    "native word alignments", "symbolic state transitions", "permuted alphabet labels",
    "periodic key shifts", "spatial row correlations", "temporal frame displacements",
    "register nibble patterns", "balanced bit densities", "flat keystream windows",
)
_PROSE_ADVERBS: Tuple[str, ...] = (
    "without preset delimiters", "across arbitrary byte encodings", "under bijective relabeling",
    "from raw binary input alone", "with exact integer arithmetic", "before any symbolic cut",
    "at matched dyadic scales", "while refusing spurious structure", "using zero random seeds",
    "through a single entry door", "over sliding causal horizons", "across sharp scene transitions",
    "between adjacent intervals",
)
_PROSE_CONNECTORS: Tuple[str, ...] = (
    "whereas", "because", "while", "whenever", "although", "provided that", "and thus", "so that",
)

_C23_SNIPPETS: Tuple[str, ...] = (
    (
        "static size_t dyadic_gcd(size_t a, size_t b) {\n"
        "    while (b) { size_t r = a % b; a = b; b = r; }\n"
        "    return a;\n"
        "}\n"
    ),
    (
        "static uint64_t parity_fold(const uint8_t *buf, size_t n, size_t lag) {\n"
        "    uint64_t hits = 0;\n"
        "    for (size_t i = lag; i < n; i++) hits += (uint64_t)(buf[i] == buf[i - lag]);\n"
        "    return hits;\n"
        "}\n"
    ),
    (
        "static size_t valuation_two(uint32_t x) {\n"
        "    if (!x) return 32;\n"
        "    size_t k = 0;\n"
        "    while ((x & 1u) == 0u) { x >>= 1; k++; }\n"
        "    return k;\n"
        "}\n"
    ),
    (
        "static uint64_t arch_l1_step(const int16_t *xs, size_t n) {\n"
        "    uint64_t acc = 0;\n"
        "    for (size_t i = 1; i < n; i++) {\n"
        "        int32_t d = (int32_t)xs[i] - (int32_t)xs[i - 1];\n"
        "        acc += (uint64_t)(d < 0 ? -d : d);\n"
        "    }\n"
        "    return acc;\n"
        "}\n"
    ),
)

_PY_SNIPPETS: Tuple[str, ...] = (
    (
        "def exact_prefix_sums(values):\n"
        "    out, total = [], 0\n"
        "    for item in values:\n"
        "        total += item\n"
        "        out.append(total)\n"
        "    return out\n"
    ),
    (
        "def invert_derangement(perm):\n"
        "    inv = [0] * len(perm)\n"
        "    for idx, val in enumerate(perm):\n"
        "        inv[val] = idx\n"
        "    return inv\n"
    ),
    (
        "def lag_coincidence_count(buf, lag):\n"
        "    hits = 0\n"
        "    for i in range(lag, len(buf)):\n"
        "        if buf[i] == buf[i - lag]:\n"
        "            hits += 1\n"
        "    return hits\n"
    ),
    (
        "def modular_affine_step(x, a, b, mod):\n"
        "    return (a * x + b) % mod\n"
    ),
)


def gen_structured_prose(n_bytes: int = SINGLE_BYTES, block_offset: int = 0) -> bytes:
    """Rich non-repeating deterministic technical prose (coprime prime strides)."""
    out = bytearray()
    i = block_offset
    while len(out) < n_bytes:
        s1 = _PROSE_SUBJECTS[(i * 5 + (i // 18) * 3) % len(_PROSE_SUBJECTS)]
        v1 = _PROSE_VERBS[(i * 7 + (i // 17) * 2) % len(_PROSE_VERBS)]
        o1 = _PROSE_OBJECTS[(i * 11 + (i // 15) * 4) % len(_PROSE_OBJECTS)]
        a1 = _PROSE_ADVERBS[(i * 3 + (i // 13) * 5) % len(_PROSE_ADVERBS)]
        conn = _PROSE_CONNECTORS[(i * 5 + 1) % len(_PROSE_CONNECTORS)]
        s2 = _PROSE_SUBJECTS[(i * 13 + 7) % len(_PROSE_SUBJECTS)]
        v2 = _PROSE_VERBS[(i * 11 + 4) % len(_PROSE_VERBS)]
        o2 = _PROSE_OBJECTS[(i * 7 + 9) % len(_PROSE_OBJECTS)]
        a2 = _PROSE_ADVERBS[(i * 5 + 2) % len(_PROSE_ADVERBS)]
        sent = f"{s1.capitalize()} {v1} {o1} {a1}, {conn} {s2} {v2} {o2} {a2}.\n"
        out.extend(sent.encode("ascii"))
        if i % 4 == 3:
            out.extend(b"\n")
        i += 1
    return bytes(out[:n_bytes])


def gen_prose_equations(n_bytes: int = SINGLE_BYTES, block_offset: int = 0) -> bytes:
    """Structured technical prose interleaved with deterministic modular equations."""
    out = bytearray()
    i = block_offset
    while len(out) < n_bytes:
        s1 = _PROSE_SUBJECTS[(i * 5 + (i // 18) * 3) % len(_PROSE_SUBJECTS)]
        v1 = _PROSE_VERBS[(i * 7 + (i // 17) * 2) % len(_PROSE_VERBS)]
        o1 = _PROSE_OBJECTS[(i * 11 + (i // 15) * 4) % len(_PROSE_OBJECTS)]
        a1 = _PROSE_ADVERBS[(i * 3 + (i // 13) * 5) % len(_PROSE_ADVERBS)]
        a = (i * 7 + 3) % 13
        b = (i * 11 + 5) % 13
        m = (5, 7, 10, 13)[i & 3]
        eq = f"({a % m} + {b % m}) mod {m} = {(a + b) % m}; ({a % m} * {b % m}) mod {m} = {(a * b) % m}\n"
        out.extend(f"{s1.capitalize()} {v1} {o1} {a1}.\n".encode("ascii"))
        out.extend(eq.encode("ascii"))
        if i % 3 == 2:
            out.extend(b"\n")
        i += 1
    return bytes(out[:n_bytes])


def make_s256_derangement() -> bytes:
    """Exact fixed-point-free S_256 bijection: p(b) = (131*b + 97) mod 256."""
    perm = [(131 * b + 97) & 0xFF for b in range(256)]
    if len(set(perm)) != 256 or any(perm[b] == b for b in range(256)):
        raise AssertionError("invalid S_256 derangement")
    return bytes(perm)


def gen_cipher_sigma1(n_bytes: int = SINGLE_BYTES, block_offset: int = 0) -> bytes:
    """Modality 5a: S_256 monoalphabetic derangement over structured prose/equations."""
    return gen_prose_equations(n_bytes, block_offset=block_offset).translate(make_s256_derangement())


def gen_cipher_vigenere(n_bytes: int = SINGLE_BYTES, block_offset: int = 0) -> bytes:
    """Modality 5b: Vigenere cipher (period L=7, raw byte addition mod 256) over prose."""
    plain = gen_structured_prose(n_bytes, block_offset=block_offset)
    klen = len(VIGENERE_KEY)
    return bytes((b + VIGENERE_KEY[i % klen]) & 0xFF for i, b in enumerate(plain))


def gen_cipher_lfsr_byte(n_bytes: int = SINGLE_BYTES, domain_suffix: bytes = b"") -> bytes:
    """Modality 5c: Byte-aligned 3-tap recurrence b[t] = b[t-1] ^ b[t-3] with flat H1 ~ 8.0.

    Autonomous b[t] = b[t-1] ^ b[t-3] over F_2^8 has period 7 (primitive polynomial
    x^3 + x + 1). Seeding each 7-byte simplex-code block with 3 fresh deterministic
    SHA-256 bytes and expanding the remaining 4 bytes by b[t] = b[t-1] ^ b[t-3]
    yields provably flat 1/2/4/8-bit marginals (H1 ~ 7.99 b/B), zero pairwise mutual
    information at every lag (2-wise independent!), and massive 3-body XOR synergy
    I_3 at lags (1, 3) (exact b[t] == b[t-1] ^ b[t-3] on 4/7 = 57.1% of all bytes).
    """
    n_blocks = (n_bytes + 6) // 7
    seeds = _sha256_counter_stream(b"holonics-v5.3-lfsr-byte:" + domain_suffix, n_blocks * 3)
    out = bytearray(n_blocks * 7)
    s_pos = 0
    o_pos = 0
    for _ in range(n_blocks):
        b0 = seeds[s_pos]
        b1 = seeds[s_pos + 1]
        b2 = seeds[s_pos + 2]
        s_pos += 3
        b3 = b2 ^ b0
        b4 = b3 ^ b1
        b5 = b4 ^ b2
        b6 = b5 ^ b3
        out[o_pos] = b0
        out[o_pos + 1] = b1
        out[o_pos + 2] = b2
        out[o_pos + 3] = b3
        out[o_pos + 4] = b4
        out[o_pos + 5] = b5
        out[o_pos + 6] = b6
        o_pos += 7
    return bytes(out[:n_bytes])


def gen_cipher_lfsr_bit(n_bytes: int = SINGLE_BYTES, seed: int = 0xACE1) -> bytes:
    """Modality 5d: Classic 16-bit maximal Fibonacci LFSR (x^16 + x^14 + x^13 + x^11 + 1)."""
    state = seed & 0xFFFF
    if state == 0:
        state = 0xACE1
    out = bytearray(n_bytes)
    for byte_idx in range(n_bytes):
        val = 0
        for bit_idx in range(8):
            if state & 1:
                val |= 1 << bit_idx
            fb = ((state >> 0) ^ (state >> 2) ^ (state >> 3) ^ (state >> 5)) & 1
            state = (state >> 1) | (fb << 15)
        out[byte_idx] = val
    return bytes(out)


def gen_otp_negative_control(n_bytes: int = SINGLE_BYTES) -> bytes:
    """Modality 5e: Strict OTP negative control via SHA-256 counter keystream."""
    return _sha256_counter_stream(OTP_DOMAIN_TAG, n_bytes)


def gen_prose_code(n_bytes: int = SINGLE_BYTES, block_offset: int = 0) -> bytes:
    """Modality 6: Deterministic multi-paragraph technical prose + C23 + Python source code."""
    out = bytearray()
    k = block_offset
    while len(out) < n_bytes:
        # 2-sentence technical prose paragraph
        sents: List[str] = []
        for j in range(2):
            idx = k * 2 + j
            s = _PROSE_SUBJECTS[(idx * 5 + (idx // 18) * 3) % len(_PROSE_SUBJECTS)]
            v = _PROSE_VERBS[(idx * 7 + (idx // 17) * 2) % len(_PROSE_VERBS)]
            o = _PROSE_OBJECTS[(idx * 11 + (idx // 15) * 4) % len(_PROSE_OBJECTS)]
            a = _PROSE_ADVERBS[(idx * 3 + (idx // 13) * 5) % len(_PROSE_ADVERBS)]
            sents.append(f"{s.capitalize()} {v} {o} {a}.")
        out.extend((" ".join(sents) + "\n\n").encode("ascii"))
        if k % 2 == 0:
            hdr = f"/* module_block_{k % 32:02d} scale={1 << (k & 3)} */\n"
            out.extend((hdr + _C23_SNIPPETS[(k // 2) % len(_C23_SNIPPETS)] + "\n").encode("ascii"))
        else:
            hdr = f"# module_block_{k % 32:02d} stride={(k % 7) + 1}\n"
            out.extend((hdr + _PY_SNIPPETS[(k // 2) % len(_PY_SNIPPETS)] + "\n").encode("ascii"))
        k += 1
    return bytes(out[:n_bytes])


def _gen_mixed_64k_block(elf_src: Optional[str] = None, variant: int = 0) -> bytes:
    """Build ONE exact 64 KiB blind concatenation of all 6 structured modalities (ZERO tags)."""
    s_prose = gen_prose_code(11 * KIB, block_offset=variant * 19)
    s_pcm = gen_pcm16_audio(10 * KIB, phase_offset=variant * 7)
    s_r90 = gen_ca_rule90(5 * KIB, seed_mask=(variant * 0x01010101))
    s_r110 = gen_ca_rule110(5 * KIB, defect_shift=variant * 5)
    s_ras = gen_raster_2d_video(11 * KIB, frame_offset=variant * 3)
    s_elf = gen_raw_elf_code(11 * KIB, elf_src=elf_src, fn_offset=variant * 13)
    s_sig1 = gen_cipher_sigma1(5632, block_offset=variant * 11)
    s_vig = gen_cipher_vigenere(5632, block_offset=variant * 17)
    raw = s_prose + s_pcm + s_r90 + s_r110 + s_ras + s_elf + s_sig1 + s_vig
    if len(raw) != LARGE_BYTES:
        raise AssertionError(f"mixed 64k block expected {LARGE_BYTES}, got {len(raw)}")
    return raw


def gen_mixed_blind_stream(n_bytes: int = LARGE_BYTES, elf_src: Optional[str] = None) -> bytes:
    """Modality 7: Blind multi-modality concatenation (ZERO modality tags or separators)."""
    if n_bytes == LARGE_BYTES:
        return _gen_mixed_64k_block(elf_src=elf_src, variant=0)
    # For throughput streams (e.g. 8 MiB), compose 4 distinct 64 KiB multi-modality blocks
    # (256 KiB unique varied regimes) and tile cleanly to exact target byte length.
    blocks = [_gen_mixed_64k_block(elf_src=elf_src, variant=v) for v in range(4)]
    unit = b"".join(blocks)
    reps, rem = divmod(n_bytes, len(unit))
    return unit * reps + unit[:rem]


# ---------------------------------------------------------------------------
# Single-entry-door `athena` CLI runner & `planes:` telemetry parser
# ---------------------------------------------------------------------------

def parse_planes_line(status_text: str) -> Tuple[Optional[str], Dict[str, int]]:
    """Extract exact raw `planes:` line and parsed integer telemetry dictionary."""
    for raw_line in status_text.splitlines():
        stripped = raw_line.strip()
        if stripped.startswith("planes:"):
            parsed: Dict[str, int] = {k: 0 for k in PLANES_FIELDS}
            for m in re.finditer(r"([A-Za-z0-9_]+)=(-?\d+)", stripped):
                parsed[m.group(1)] = int(m.group(2))
            return stripped, parsed
    return None, {k: 0 for k in PLANES_FIELDS}


def parse_status_summary(status_text: str, state_bytes: int) -> Dict:
    """Parse `planes:` telemetry plus standard `athena status` context observables."""
    planes_raw, planes = parse_planes_line(status_text)
    info: Dict = {
        "state_bytes": state_bytes,
        "format": None,
        "heard_segments": 0,
        "heard_octets": 0,
        "lv0_vertices": 0,
        "lv0_ports": 0,
        "lv0_units": 0,
        "pixel_ports": 0,
        "lv1_vertices": 0,
        "rings_frames": 0,
        "codec_sym_bytes": 0,
        "codec_sen_bytes": 0,
        "codec_bin_bytes": 0,
        "planes_present": planes_raw is not None,
        "planes_raw": planes_raw,
        "planes": planes,
    }
    for line in status_text.splitlines():
        if line.startswith("athena ") and ": " in line:
            m = re.search(r":\s*([^,]+),\s*made with", line)
            if m:
                info["format"] = m.group(1).strip()
        elif line.startswith("heard:"):
            m = re.search(r"(\d+)\s+segments,\s+(\d+)\s+octets", line)
            if m:
                info["heard_segments"] = int(m.group(1))
                info["heard_octets"] = int(m.group(2))
        elif line.startswith("level 0:") and "ports" in line:
            m = re.search(r"level 0:\s*(\d+)\s+vertices,\s+(\d+)\s+ports,\s+(\d+)\s+units", line)
            if m:
                info["lv0_vertices"] = int(m.group(1))
                info["lv0_ports"] = int(m.group(2))
                info["lv0_units"] = int(m.group(3))
            mp = re.search(r"(\d+)\s+pixel_ports", line)
            if mp:
                info["pixel_ports"] = int(mp.group(1))
        elif line.startswith("level 1:") and "ports" in line:
            m = re.search(r"level 1:\s*(\d+)\s+vertices", line)
            if m:
                info["lv1_vertices"] = int(m.group(1))
        elif line.startswith("organs:"):
            m = re.search(r"codec\s+sym=(\d+)\s+sen=(\d+)\s+bin=(\d+)", line)
            if m:
                info["codec_sym_bytes"] = int(m.group(1))
                info["codec_sen_bytes"] = int(m.group(2))
                info["codec_bin_bytes"] = int(m.group(3))
            mr = re.search(r"rings_frames=(\d+)", line)
            if mr:
                info["rings_frames"] = int(mr.group(1))
    return info


class AthenaDoorCLI:
    """Drives `athena` strictly through the single blind entry door: new -> hear -> status."""

    def __init__(self, binary: str, use_card: bool = False, timeout: int = 300):
        self.binary = os.path.abspath(binary)
        self.use_card = use_card
        self.timeout = timeout

    @property
    def card_arg(self) -> str:
        return "card" if self.use_card else "card=here"

    def _run(self, args: List[str]) -> subprocess.CompletedProcess:
        cmd = [self.binary] + args + [self.card_arg]
        return subprocess.run(cmd, capture_output=True, timeout=self.timeout)

    def run_blind_stream(self, stream_path: str, work_dir: str) -> Dict:
        """Create fresh Athena state, hear one raw stream file, return status & wall times."""
        state_dir = os.path.join(work_dir, "state_dir")
        t0 = time.monotonic()
        p_new = self._run(["new", state_dir])
        t_new = time.monotonic() - t0
        if p_new.returncode != 0:
            raise RuntimeError(
                f"athena new ({self.card_arg}) failed rc={p_new.returncode}: "
                f"{p_new.stderr.decode('utf-8', 'replace').strip()}"
            )

        t1 = time.monotonic()
        p_hear = self._run(["hear", state_dir, stream_path])
        t_hear = time.monotonic() - t1
        if p_hear.returncode != 0:
            raise RuntimeError(
                f"athena hear ({self.card_arg}) failed rc={p_hear.returncode}: "
                f"{p_hear.stderr.decode('utf-8', 'replace').strip()}"
            )

        t2 = time.monotonic()
        p_status = self._run(["status", state_dir])
        t_status = time.monotonic() - t2
        if p_status.returncode != 0:
            raise RuntimeError(
                f"athena status ({self.card_arg}) failed rc={p_status.returncode}: "
                f"{p_status.stderr.decode('utf-8', 'replace').strip()}"
            )

        status_text = p_status.stdout.decode("utf-8", "replace")
        state_file = os.path.join(state_dir, "state")
        state_bytes = os.path.getsize(state_file) if os.path.exists(state_file) else 0
        parsed = parse_status_summary(status_text, state_bytes)
        parsed["timings_s"] = {
            "new": round(t_new, 4),
            "hear": round(t_hear, 4),
            "status": round(t_status, 4),
            "total": round(t_new + t_hear + t_status, 4),
        }
        parsed["card_mode"] = self.card_arg
        return parsed


# ---------------------------------------------------------------------------
# Case registry & exact v5.3 gate predicates
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class CaseSpec:
    case_id: str
    modality: str
    description: str
    expected_bytes: int
    required: bool
    is_otp: bool
    make_stream: Callable[[], bytes]
    evaluate: Callable[[Dict], Tuple[bool, List[str], str]]


def _require_planes(st: Dict) -> List[str]:
    if not st.get("planes_present"):
        return ["missing `planes:` line in `athena status`"]
    return []


def _check_ca_rule90(st: Dict) -> Tuple[bool, List[str], str]:
    errs = _require_planes(st)
    if errs:
        return False, errs, "no planes telemetry"
    p = st["planes"]
    if p["cells"] < 1:
        errs.append(f"cells={p['cells']} < 1")
    if p["w_star"] != 1:
        errs.append(f"w_star={p['w_star']} != 1")
    if p["deg_q16"] <= 0:
        errs.append(f"deg_q16={p['deg_q16']} <= 0")
    if p["otp_refused"] != 0:
        errs.append(f"otp_refused={p['otp_refused']} != 0")
    if not (p["i3_q16"] > 0 or p["delta"] in (4, 32)):
        errs.append(f"need i3_q16>0 or delta in {{4,32}} (got i3_q16={p['i3_q16']}, delta={p['delta']})")
    note = f"i3={p['i3_q16']}, delta={p['delta']}"
    return not errs, errs, note


def _check_ca_rule110(st: Dict) -> Tuple[bool, List[str], str]:
    errs = _require_planes(st)
    if errs:
        return False, errs, "no planes telemetry"
    p = st["planes"]
    if p["cells"] < 1:
        errs.append(f"cells={p['cells']} < 1")
    if p["w_star"] != 1:
        errs.append(f"w_star={p['w_star']} != 1")
    if p["deg_q16"] <= 0:
        errs.append(f"deg_q16={p['deg_q16']} <= 0")
    if p["otp_refused"] != 0:
        errs.append(f"otp_refused={p['otp_refused']} != 0")
    note = f"w*={p['w_star']}, delta={p['delta']}"
    return not errs, errs, note


def _check_pcm16_audio(st: Dict) -> Tuple[bool, List[str], str]:
    errs = _require_planes(st)
    if errs:
        return False, errs, "no planes telemetry"
    p = st["planes"]
    if p["cells"] < 1:
        errs.append(f"cells={p['cells']} < 1")
    if p["w_star"] != 16:
        errs.append(f"w_star={p['w_star']} != 16")
    if p["arch_q16"] <= p["padic_q16"]:
        errs.append(f"arch_q16={p['arch_q16']} <= padic_q16={p['padic_q16']}")
    if p["dh_q16"] <= 0:
        errs.append(f"dh_q16={p['dh_q16']} <= 0")
    if p["deg_q16"] <= 0:
        errs.append(f"deg_q16={p['deg_q16']} <= 0")
    if p["otp_refused"] != 0:
        errs.append(f"otp_refused={p['otp_refused']} != 0")
    note = f"arch={p['arch_q16']}>padic={p['padic_q16']}, dh={p['dh_q16']}"
    return not errs, errs, note


def _check_raster_2d_video(st: Dict) -> Tuple[bool, List[str], str]:
    errs = _require_planes(st)
    if errs:
        return False, errs, "no planes telemetry"
    p = st["planes"]
    if p["cells"] < 1:
        errs.append(f"cells={p['cells']} < 1")
    if p["w_star"] != 8:
        errs.append(f"w_star={p['w_star']} != 8")
    if p["arch_q16"] <= 0:
        errs.append(f"arch_q16={p['arch_q16']} <= 0")
    if p["dh_q16"] <= 0:
        errs.append(f"dh_q16={p['dh_q16']} <= 0")
    if p["deg_q16"] <= 0:
        errs.append(f"deg_q16={p['deg_q16']} <= 0")
    if p["otp_refused"] != 0:
        errs.append(f"otp_refused={p['otp_refused']} != 0")
    if p["delta"] <= 0:
        errs.append(f"delta={p['delta']} <= 0")
    stride_hit = p["delta"] in (1, 32, 64, 1024)
    note = f"delta={p['delta']}{'(stride)' if stride_hit else ''}, arch={p['arch_q16']}, dh={p['dh_q16']}"
    return not errs, errs, note


def _check_raw_elf_code(st: Dict) -> Tuple[bool, List[str], str]:
    errs = _require_planes(st)
    if errs:
        return False, errs, "no planes telemetry"
    p = st["planes"]
    if p["cells"] < 1:
        errs.append(f"cells={p['cells']} < 1")
    if p["w_star"] not in (4, 8):
        errs.append(f"w_star={p['w_star']} not in {{4,8}}")
    if p["padic_q16"] <= 0:
        errs.append(f"padic_q16={p['padic_q16']} <= 0")
    if p["deg_q16"] <= 0:
        errs.append(f"deg_q16={p['deg_q16']} <= 0")
    if p["otp_refused"] != 0:
        errs.append(f"otp_refused={p['otp_refused']} != 0")
    note = f"w*={p['w_star']}, padic={p['padic_q16']}"
    return not errs, errs, note


def _check_cipher_sigma1(st: Dict) -> Tuple[bool, List[str], str]:
    errs = _require_planes(st)
    if errs:
        return False, errs, "no planes telemetry"
    p = st["planes"]
    if p["cells"] < 1:
        errs.append(f"cells={p['cells']} < 1")
    if p["w_star"] != 8:
        errs.append(f"w_star={p['w_star']} != 8")
    if p["deg_q16"] <= 0:
        errs.append(f"deg_q16={p['deg_q16']} <= 0")
    if p["otp_refused"] != 0:
        errs.append(f"otp_refused={p['otp_refused']} != 0")
    note = f"S_256 blind w*={p['w_star']}, deg={p['deg_q16']}"
    return not errs, errs, note


def _check_cipher_vigenere(st: Dict) -> Tuple[bool, List[str], str]:
    errs = _require_planes(st)
    if errs:
        return False, errs, "no planes telemetry"
    p = st["planes"]
    if p["cells"] < 1:
        errs.append(f"cells={p['cells']} < 1")
    if p["deg_q16"] <= 0:
        errs.append(f"deg_q16={p['deg_q16']} <= 0")
    if p["otp_refused"] != 0:
        errs.append(f"otp_refused={p['otp_refused']} != 0")
    exact_l = p["delta"] == len(VIGENERE_KEY)
    note = f"delta={p['delta']} vs L={len(VIGENERE_KEY)} ({'EXACT' if exact_l else 'reported'})"
    return not errs, errs, note


def _check_cipher_lfsr_byte(st: Dict) -> Tuple[bool, List[str], str]:
    errs = _require_planes(st)
    if errs:
        return False, errs, "no planes telemetry"
    p = st["planes"]
    if p["cells"] < 1:
        errs.append(f"cells={p['cells']} < 1")
    if p["i3_q16"] <= 0:
        errs.append(f"i3_q16={p['i3_q16']} <= 0")
    if p["deg_q16"] <= 0:
        errs.append(f"deg_q16={p['deg_q16']} <= 0")
    if p["otp_refused"] != 0:
        errs.append(f"otp_refused={p['otp_refused']} != 0")
    note = f"i3={p['i3_q16']}, deg={p['deg_q16']}"
    return not errs, errs, note


def _check_cipher_lfsr_bit_telemetry(st: Dict) -> Tuple[bool, List[str], str]:
    errs = _require_planes(st)
    if errs:
        return False, errs, "no planes telemetry"
    p = st["planes"]
    note = f"telemetry: cells={p['cells']} w*={p['w_star']} i3={p['i3_q16']} otp_ref={p['otp_refused']}"
    return True, [], note


def _check_otp_strict(st: Dict) -> Tuple[bool, List[str], str]:
    errs = _require_planes(st)
    if errs:
        return False, errs, "no planes telemetry"
    p = st["planes"]
    if p["cells"] != 0:
        errs.append(f"cells={p['cells']} != 0 (OTP FALSE CELL!)")
    if p["w_star"] != 0:
        errs.append(f"w_star={p['w_star']} != 0")
    if p["deg_q16"] != 0:
        errs.append(f"deg_q16={p['deg_q16']} != 0")
    if p["otp_refused"] < 1:
        errs.append(f"otp_refused={p['otp_refused']} < 1")
    note = f"STRICT OTP: cells={p['cells']}, refused={p['otp_refused']}"
    return not errs, errs, note


def _check_prose_code(st: Dict) -> Tuple[bool, List[str], str]:
    errs = _require_planes(st)
    if errs:
        return False, errs, "no planes telemetry"
    p = st["planes"]
    if p["cells"] < 1:
        errs.append(f"cells={p['cells']} < 1")
    if p["w_star"] != 8:
        errs.append(f"w_star={p['w_star']} != 8")
    if p["deg_q16"] <= 0:
        errs.append(f"deg_q16={p['deg_q16']} <= 0")
    if p["otp_refused"] != 0:
        errs.append(f"otp_refused={p['otp_refused']} != 0")
    note = f"w*={p['w_star']}, deg={p['deg_q16']}"
    return not errs, errs, note


def _check_mixed_blind(st: Dict) -> Tuple[bool, List[str], str]:
    errs = _require_planes(st)
    if errs:
        return False, errs, "no planes telemetry"
    p = st["planes"]
    if p["cells"] < 1:
        errs.append(f"cells={p['cells']} < 1")
    if p["dh_q16"] <= 0:
        errs.append(f"dh_q16={p['dh_q16']} <= 0")
    if p["deg_q16"] <= 0:
        errs.append(f"deg_q16={p['deg_q16']} <= 0")
    if p["otp_refused"] != 0:
        errs.append(f"otp_refused={p['otp_refused']} != 0")
    note = f"6-regime blind: cells={p['cells']}, dh={p['dh_q16']}"
    return not errs, errs, note


def build_case_specs(elf_src: Optional[str] = None) -> List[CaseSpec]:
    return [
        CaseSpec(
            case_id="ca_rule90",
            modality="M1_ca_1bit",
            description="32-bit wide Rule 90 CA (4,096 gens, raw packed bits)",
            expected_bytes=SINGLE_BYTES,
            required=True,
            is_otp=False,
            make_stream=lambda: gen_ca_rule90(SINGLE_BYTES),
            evaluate=_check_ca_rule90,
        ),
        CaseSpec(
            case_id="ca_rule110",
            modality="M1_ca_1bit",
            description="64-bit wide Rule 110 ring (ether + gliders, 2,048 gens)",
            expected_bytes=SINGLE_BYTES,
            required=True,
            is_otp=False,
            make_stream=lambda: gen_ca_rule110(SINGLE_BYTES),
            evaluate=_check_ca_rule110,
        ),
        CaseSpec(
            case_id="pcm16_audio",
            modality="M2_pcm16_audio",
            description="16-bit LE PCM harmonic (T=32) -> transient -> harmonic (T=16)",
            expected_bytes=SINGLE_BYTES,
            required=True,
            is_otp=False,
            make_stream=lambda: gen_pcm16_audio(SINGLE_BYTES),
            evaluate=_check_pcm16_audio,
        ),
        CaseSpec(
            case_id="raster_2d_video",
            modality="M3_raster_2d",
            description="16 frames 32x32 8-bit grayscale (+1,+1 bar -> scene cut -> -1,+1 ramp)",
            expected_bytes=SINGLE_BYTES,
            required=True,
            is_otp=False,
            make_stream=lambda: gen_raster_2d_video(SINGLE_BYTES),
            evaluate=_check_raster_2d_video,
        ),
        CaseSpec(
            case_id="raw_elf_code",
            modality="M4_machine_code",
            description="Raw x86-64 aligned machine-code templates" + (f" ({elf_src})" if elf_src else ""),
            expected_bytes=SINGLE_BYTES,
            required=True,
            is_otp=False,
            make_stream=lambda: gen_raw_elf_code(SINGLE_BYTES, elf_src=elf_src),
            evaluate=_check_raw_elf_code,
        ),
        CaseSpec(
            case_id="cipher_sigma1",
            modality="M5_cryptanalysis",
            description="S_256 monoalphabetic derangement over structured prose/equations",
            expected_bytes=SINGLE_BYTES,
            required=True,
            is_otp=False,
            make_stream=lambda: gen_cipher_sigma1(SINGLE_BYTES),
            evaluate=_check_cipher_sigma1,
        ),
        CaseSpec(
            case_id="cipher_vigenere",
            modality="M5_cryptanalysis",
            description="Vigenere byte-add cipher (period L=7) over structured prose",
            expected_bytes=SINGLE_BYTES,
            required=True,
            is_otp=False,
            make_stream=lambda: gen_cipher_vigenere(SINGLE_BYTES),
            evaluate=_check_cipher_vigenere,
        ),
        CaseSpec(
            case_id="cipher_lfsr_byte",
            modality="M5_cryptanalysis",
            description="Byte-aligned 3-tap XOR recurrence b[t]=b[t-1]^b[t-3] (flat H1~8.0)",
            expected_bytes=SINGLE_BYTES,
            required=True,
            is_otp=False,
            make_stream=lambda: gen_cipher_lfsr_byte(SINGLE_BYTES),
            evaluate=_check_cipher_lfsr_byte,
        ),
        CaseSpec(
            case_id="cipher_lfsr_bit",
            modality="M5_cryptanalysis",
            description="Classic 16-bit maximal Fibonacci LFSR x^16+x^14+x^13+x^11+1 (telemetry)",
            expected_bytes=SINGLE_BYTES,
            required=False,
            is_otp=False,
            make_stream=lambda: gen_cipher_lfsr_bit(SINGLE_BYTES),
            evaluate=_check_cipher_lfsr_bit_telemetry,
        ),
        CaseSpec(
            case_id="otp_negative_control",
            modality="M5_otp_control",
            description="STRICT OTP negative control (16 KiB SHA-256 counter stream)",
            expected_bytes=SINGLE_BYTES,
            required=True,
            is_otp=True,
            make_stream=lambda: gen_otp_negative_control(SINGLE_BYTES),
            evaluate=_check_otp_strict,
        ),
        CaseSpec(
            case_id="otp_64k",
            modality="M5_otp_control",
            description="STRICT OTP scaling control (64 KiB SHA-256 counter stream)",
            expected_bytes=LARGE_BYTES,
            required=True,
            is_otp=True,
            make_stream=lambda: gen_otp_negative_control(LARGE_BYTES),
            evaluate=_check_otp_strict,
        ),
        CaseSpec(
            case_id="prose_code",
            modality="M6_prose_code",
            description="Multi-paragraph technical prose + C23 + Python source code",
            expected_bytes=SINGLE_BYTES,
            required=True,
            is_otp=False,
            make_stream=lambda: gen_prose_code(SINGLE_BYTES),
            evaluate=_check_prose_code,
        ),
        CaseSpec(
            case_id="mixed_blind_stream",
            modality="M7_mixed_blind",
            description="All 6 structured modalities concatenated blind (64 KiB, zero tags)",
            expected_bytes=LARGE_BYTES,
            required=True,
            is_otp=False,
            make_stream=lambda: gen_mixed_blind_stream(LARGE_BYTES, elf_src=elf_src),
            evaluate=_check_mixed_blind,
        ),
    ]


# ---------------------------------------------------------------------------
# Self-test for deterministic generators (--self-test-generators)
# ---------------------------------------------------------------------------

def _verify_zero_prng_imports() -> bool:
    """Inspect this module's AST to verify `random` / `secrets` are never imported."""
    with open(os.path.abspath(__file__), "r", encoding="utf-8") as f:
        tree = ast.parse(f.read(), filename=__file__)
    forbidden = {"random", "secrets", "numpy", "scipy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden:
                    return False
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden:
                return False
    return True


def run_self_test_generators(elf_src: Optional[str] = None) -> Tuple[bool, Dict]:
    """Verify exact lengths, determinism, histograms, and modality invariants (zero PRNG)."""
    zero_prng = _verify_zero_prng_imports()
    if not zero_prng:
        raise AssertionError("forbidden PRNG/non-stdlib import detected in blind_bitstream_panel")

    specs = build_case_specs(elf_src=elf_src)
    results: List[Dict] = []
    all_ok = True

    for spec in specs:
        raw1 = spec.make_stream()
        raw2 = spec.make_stream()
        h1_sha = hashlib.sha256(raw1).hexdigest()
        h2_sha = hashlib.sha256(raw2).hexdigest()
        stats = inspect_stream(raw1)
        errs: List[str] = []
        extra: Dict = {}

        if raw1 != raw2 or h1_sha != h2_sha:
            errs.append("non-deterministic output across two calls")
        if len(raw1) != spec.expected_bytes:
            errs.append(f"len={len(raw1)} != expected {spec.expected_bytes}")

        cid = spec.case_id
        if cid == "ca_rule90":
            if not (0.45 <= stats["p1"] <= 0.55):
                errs.append(f"p1={stats['p1']} not near 0.5")
            if stats["h8"] <= 7.90:
                errs.append(f"h8={stats['h8']} <= 7.90")
            bits = [(b >> i) & 1 for b in raw1 for i in range(8)]
            r90_err = sum(bits[t] ^ bits[t - 31] ^ bits[t - 33] for t in range(33, len(bits))) / (len(bits) - 33)
            nz_rows = sum(1 for i in range(0, len(raw1), 4) if raw1[i : i + 4] != b"\x00\x00\x00\x00")
            extra["r90_bit_xor_err"] = round(r90_err, 5)
            extra["nonzero_rows"] = nz_rows
            if r90_err >= 0.04:
                errs.append(f"r90_bit_xor_err={r90_err:.5f} >= 0.04")
            if nz_rows != len(raw1) // 4:
                errs.append(f"nonzero_rows={nz_rows} != {len(raw1) // 4}")

        elif cid == "ca_rule110":
            if not (0.40 <= stats["p1"] <= 0.60):
                errs.append(f"p1={stats['p1']} outside [0.40, 0.60]")
            rows = [int.from_bytes(raw1[i : i + 8], "little") for i in range(0, len(raw1), 8)]
            mask64 = (1 << 64) - 1
            bad_steps = 0
            for t in range(len(rows) - 1):
                s = rows[t]
                left = ((s << 1) | (s >> 63)) & mask64
                right = ((s >> 1) | (s << 63)) & mask64
                nxt = (s | right) ^ (left & s & right)
                if nxt != rows[t + 1]:
                    bad_steps += 1
            extra["rule110_bad_steps"] = bad_steps
            extra["unique_rows"] = len(set(rows))
            if bad_steps != 0:
                errs.append(f"rule110_bad_steps={bad_steps}")

        elif cid == "pcm16_audio":
            if stats["arch16_lag1"] <= 0.80:
                errs.append(f"arch16_lag1={stats['arch16_lag1']} <= 0.80")
            if stats["arch16_lag1"] <= stats["arch8_lag1"] + 0.50:
                errs.append(f"arch16 ({stats['arch16_lag1']}) not >> arch8 ({stats['arch8_lag1']})")
            if stats["dh16_half"] <= 1.0 or stats["dh8_half"] <= 1.0:
                errs.append(f"insufficient regime shift dh8={stats['dh8_half']}, dh16={stats['dh16_half']}")

        elif cid == "raster_2d_video":
            low_px = sum(1 for b in raw1 if b < 8)
            extra["bytes_in_0_7"] = low_px
            if low_px != 0:
                errs.append(f"bytes_in_0_7={low_px} (must have zero 0..7 framing!)")
            if stats["arch8_lag1"] <= 0.80 or stats["arch8_lag32"] <= 0.85:
                errs.append(f"weak 2D smoothness arch8@1={stats['arch8_lag1']}, arch8@32={stats['arch8_lag32']}")
            if stats["arch8_lag1"] <= stats["arch16_lag1"] + 0.20:
                errs.append(f"w=8 smoothness ({stats['arch8_lag1']}) not > w=16 ({stats['arch16_lag1']})")
            if stats["dh8_half"] <= 1.0:
                errs.append(f"weak scene-cut dh8={stats['dh8_half']}")

        elif cid == "raw_elf_code":
            if not elf_src:
                if abs(stats["arch8_lag1"]) >= 0.20:
                    errs.append(f"arch8_lag1={stats['arch8_lag1']} unexpectedly smooth for x86-64 code")
                if stats["v2_u8_lag4"] <= 1.50:
                    errs.append(f"v2_u8_lag4={stats['v2_u8_lag4']} <= 1.50 (weak 2-adic alignment)")

        elif cid == "cipher_sigma1":
            plain = gen_prose_equations(SINGLE_BYTES)
            h8_plain = shannon_entropy(plain)
            high_bytes = sum(1 for b in raw1 if b >= 128)
            extra["plain_h8"] = round(h8_plain, 5)
            extra["high_bytes"] = high_bytes
            if abs(stats["h8"] - h8_plain) > 1e-4:
                errs.append(f"S_256 changed H8: {stats['h8']} vs {h8_plain:.5f}")
            if high_bytes == 0:
                errs.append("S_256 cipher produced no high bytes >= 128")

        elif cid == "cipher_vigenere":
            coincs = {lag: byte_coincidence(raw1, lag) for lag in range(1, 14)}
            best_lag = max(coincs, key=coincs.get)
            h_d1 = byte_diff_entropy(raw1, 1)
            h_d7 = byte_diff_entropy(raw1, 7)
            extra["best_coinc_lag"] = best_lag
            extra["coinc_lag1"] = round(coincs[1], 5)
            extra["coinc_lag7"] = round(coincs[7], 5)
            extra["h_diff_lag1"] = round(h_d1, 5)
            extra["h_diff_lag7"] = round(h_d7, 5)
            if best_lag != 7:
                errs.append(f"best_coinc_lag={best_lag} != 7")
            if coincs[7] <= 10.0 * max(coincs[1], 1e-6):
                errs.append(f"weak lag-7 spike: {coincs[7]:.4f} vs lag1={coincs[1]:.4f}")
            if h_d7 >= h_d1 - 0.5:
                errs.append(f"h_diff_lag7={h_d7:.3f} not < h_diff_lag1-0.5 ({h_d1:.3f})")

        elif cid == "cipher_lfsr_byte":
            eq_rate, h_xor, i3_drop = xor_synergy_byte(raw1, 1, 3)
            min_pair_hx = min(
                shannon_entropy([raw1[i] ^ raw1[i - lag] for i in range(lag, len(raw1))])
                for lag in range(1, 17)
            )
            extra["eq_rate_1_3"] = round(eq_rate, 5)
            extra["h_xor_1_3"] = round(h_xor, 5)
            extra["i3_drop_1_3"] = round(i3_drop, 5)
            extra["min_pair_h_xor"] = round(min_pair_hx, 5)
            if stats["h8"] <= 7.90:
                errs.append(f"h8={stats['h8']} <= 7.90")
            if not (0.48 <= stats["p1"] <= 0.52):
                errs.append(f"p1={stats['p1']} outside [0.48, 0.52]")
            if eq_rate < 0.50 or i3_drop <= 3.0:
                errs.append(f"weak 3-body XOR synergy: eq={eq_rate:.4f}, drop={i3_drop:.4f}")
            if min_pair_hx <= 7.90:
                errs.append(f"unintended 2-body leak: min_pair_h_xor={min_pair_hx:.4f}")

        elif cid == "cipher_lfsr_bit":
            bits = [(b >> i) & 1 for b in raw1 for i in range(8)]
            lfsr_err = sum(
                bits[t] ^ bits[t - 16] ^ bits[t - 14] ^ bits[t - 13] ^ bits[t - 11]
                for t in range(16, len(bits))
            )
            extra["lfsr16_recurrence_errors"] = lfsr_err
            if stats["h8"] <= 7.98:
                errs.append(f"h8={stats['h8']} <= 7.98")
            if not (0.49 <= stats["p1"] <= 0.51):
                errs.append(f"p1={stats['p1']} outside [0.49, 0.51]")
            if lfsr_err != 0:
                errs.append(f"lfsr16_recurrence_errors={lfsr_err}")

        elif cid == "otp_negative_control":
            _, _, i3_drop = xor_synergy_byte(raw1, 1, 3)
            max_coinc = max(byte_coincidence(raw1, lag) for lag in range(1, 17))
            extra["i3_drop_1_3"] = round(i3_drop, 5)
            extra["max_coinc_1_16"] = round(max_coinc, 5)
            if stats["h8"] <= 7.98:
                errs.append(f"OTP h8={stats['h8']} <= 7.98")
            if not (0.48 <= stats["p1"] <= 0.52):
                errs.append(f"OTP p1={stats['p1']} outside [0.48, 0.52]")
            if stats["h4"] <= 3.99 or stats["h2"] <= 1.99:
                errs.append(f"OTP sub-byte entropy not flat: h2={stats['h2']}, h4={stats['h4']}")
            if abs(stats["arch8_lag1"]) >= 0.03:
                errs.append(f"OTP arch8_lag1={stats['arch8_lag1']} too large")
            if max_coinc >= 0.01 or abs(i3_drop) >= 0.05:
                errs.append(f"OTP correlation leak: max_coinc={max_coinc:.5f}, i3_drop={i3_drop:.5f}")

        elif cid == "otp_64k":
            if stats["h8"] <= 7.99:
                errs.append(f"OTP 64k h8={stats['h8']} <= 7.99")
            if not (0.49 <= stats["p1"] <= 0.51):
                errs.append(f"OTP 64k p1={stats['p1']} outside [0.49, 0.51]")

        elif cid == "prose_code":
            non_ascii = sum(1 for b in raw1 if b not in (9, 10) and not (32 <= b <= 126))
            extra["non_ascii_bytes"] = non_ascii
            if non_ascii != 0:
                errs.append(f"non_ascii_bytes={non_ascii}")
            if not (3.5 <= stats["h8"] <= 5.5):
                errs.append(f"prose_code h8={stats['h8']} outside [3.5, 5.5]")

        elif cid == "mixed_blind_stream":
            if stats["dh8_win4k"] <= 2.5:
                errs.append(f"mixed_blind_stream dh8_win4k={stats['dh8_win4k']} <= 2.5")

        passed = not errs
        if not passed:
            all_ok = False
        results.append(
            {
                "case_id": cid,
                "modality": spec.modality,
                "passed": passed,
                "errors": errs,
                "stats": stats,
                "extra": extra,
            }
        )

    # Also verify throughput stream scaling determinism (128 KiB fast check).
    tp_n = 128 * KIB
    tp1 = gen_mixed_blind_stream(tp_n, elf_src=elf_src)
    tp2 = gen_mixed_blind_stream(tp_n, elf_src=elf_src)
    tp_ok = len(tp1) == tp_n and tp1 == tp2
    if not tp_ok:
        all_ok = False
    tp_receipt = {
        "n_bytes": len(tp1),
        "sha256": hashlib.sha256(tp1).hexdigest(),
        "deterministic": tp_ok,
    }

    report = {
        "panel": "blind_bitstream_panel",
        "mode": "self_test_generators",
        "version": PANEL_VERSION,
        "all_passed": all_ok,
        "zero_prng_verified": zero_prng,
        "generators": results,
        "throughput_scaling_check": tp_receipt,
    }
    return all_ok, report


def print_self_test_table(report: Dict) -> None:
    status_str = "PASS" if report["all_passed"] else "FAIL"
    print(f"=== blind_bitstream_panel {report['version']} --self-test-generators: {status_str} ===")
    print(
        f"{'case':<22s} {'bytes':>6s} {'sha256[:12]':<12s} {'p1':>7s} "
        f"{'H4':>6s} {'H8':>6s} {'H16':>6s} {'dH8':>6s} {'arch8':>7s} {'arch16':>7s} {'v2@4':>6s} {'ok':>4s}"
    )
    for g in report["generators"]:
        s = g["stats"]
        ok = "PASS" if g["passed"] else "FAIL"
        print(
            f"{g['case_id']:<22s} {s['n_bytes']:6d} {s['sha256'][:12]:<12s} {s['p1']:7.4f} "
            f"{s['h4']:6.3f} {s['h8']:6.3f} {s['h16']:6.3f} {s['dh8_win4k']:6.3f} "
            f"{s['arch8_lag1']:+7.3f} {s['arch16_lag1']:+7.3f} {s['v2_u8_lag4']:6.2f} {ok:>4s}"
        )
        if g["errors"]:
            print(f"    ERRORS: {'; '.join(g['errors'])}")
    tp = report["throughput_scaling_check"]
    print(
        f"  throughput_128k_check: ok={tp['deterministic']} bytes={tp['n_bytes']} sha256={tp['sha256'][:16]}"
    )
    print(f"  zero_prng_verified: {report['zero_prng_verified']}")


# ---------------------------------------------------------------------------
# Full evaluation runner (single blind door + optional parity + throughput)
# ---------------------------------------------------------------------------

def run_panel(args: argparse.Namespace) -> Tuple[int, Dict]:
    t0 = time.monotonic()
    specs = build_case_specs(elf_src=args.elf_src)
    if args.only:
        want = {tok.strip() for tok in args.only.split(",") if tok.strip()}
        unknown = sorted(want - {s.case_id for s in specs})
        if unknown:
            raise ValueError(f"unknown case IDs in --only: {', '.join(unknown)}")
        specs = [s for s in specs if s.case_id in want]

    primary_cli = AthenaDoorCLI(args.bin, use_card=args.card, timeout=args.timeout)
    cpu_cli = AthenaDoorCLI(args.bin, use_card=False, timeout=args.timeout)
    gpu_cli = AthenaDoorCLI(args.bin, use_card=True, timeout=args.timeout)

    case_rows: List[Dict] = []
    parity_failures = 0
    required_total = 0
    required_passed = 0
    otp_false_cells = 0

    with tempfile.TemporaryDirectory(prefix="athena_v53_blind_") as tmp_root:
        for spec in specs:
            raw = spec.make_stream()
            stream_sha = hashlib.sha256(raw).hexdigest()
            stream_path = os.path.join(tmp_root, f"{spec.case_id}.bin")
            with open(stream_path, "wb") as f:
                f.write(raw)

            case_work = os.path.join(tmp_root, f"work_{spec.case_id}")
            os.makedirs(case_work, exist_ok=True)

            parity_info: Optional[Dict] = None
            if args.parity:
                cpu_dir = os.path.join(case_work, "cpu")
                gpu_dir = os.path.join(case_work, "gpu")
                os.makedirs(cpu_dir, exist_ok=True)
                os.makedirs(gpu_dir, exist_ok=True)
                cpu_st = cpu_cli.run_blind_stream(stream_path, cpu_dir)
                gpu_st = gpu_cli.run_blind_stream(stream_path, gpu_dir)
                bit_exact = (
                    cpu_st["planes_present"]
                    and gpu_st["planes_present"]
                    and cpu_st["planes_raw"] == gpu_st["planes_raw"]
                )
                if not bit_exact:
                    parity_failures += 1
                parity_info = {
                    "bit_exact": bit_exact,
                    "cpu_planes_raw": cpu_st["planes_raw"],
                    "gpu_planes_raw": gpu_st["planes_raw"],
                    "cpu_hear_s": cpu_st["timings_s"]["hear"],
                    "gpu_hear_s": gpu_st["timings_s"]["hear"],
                }
                st = gpu_st if args.card else cpu_st
            else:
                st = primary_cli.run_blind_stream(stream_path, case_work)

            passed, errors, note = spec.evaluate(st)
            if spec.is_otp and st["planes_present"]:
                otp_false_cells += st["planes"]["cells"]

            if spec.required:
                required_total += 1
                if passed:
                    required_passed += 1
                gate_status = "PASS" if passed else "FAIL"
            else:
                gate_status = "INFO" if passed else "FAIL"
                if not passed:
                    required_total += 1

            case_rows.append(
                {
                    "case_id": spec.case_id,
                    "modality": spec.modality,
                    "description": spec.description,
                    "required": spec.required,
                    "is_otp": spec.is_otp,
                    "n_bytes": len(raw),
                    "stream_sha256": stream_sha[:16],
                    "status": gate_status,
                    "passed": passed,
                    "errors": errors,
                    "note": note,
                    "telemetry": st,
                    "parity": parity_info,
                }
            )

        throughput_report: Optional[Dict] = None
        throughput_ok = True
        if args.throughput_mib > 0:
            tp_bytes = max(LARGE_BYTES, (int(round(args.throughput_mib * MIB)) // 64) * 64)
            t_gen0 = time.monotonic()
            tp_raw = gen_mixed_blind_stream(tp_bytes, elf_src=args.elf_src)
            t_gen = time.monotonic() - t_gen0
            tp_path = os.path.join(tmp_root, "throughput_mixed.bin")
            with open(tp_path, "wb") as f:
                f.write(tp_raw)
            tp_work = os.path.join(tmp_root, "work_throughput")
            os.makedirs(tp_work, exist_ok=True)
            tp_st = primary_cli.run_blind_stream(tp_path, tp_work)
            hear_s = max(tp_st["timings_s"]["hear"], 1e-6)
            actual_mib = tp_bytes / MIB
            mibps = actual_mib / hear_s
            min_mibps = args.baseline_mibps * (1.0 - args.max_regression_pct / 100.0)
            regression_pct = 100.0 * (args.baseline_mibps - mibps) / max(args.baseline_mibps, 1e-9)

            tp_errs = _require_planes(tp_st)
            if not tp_errs:
                p = tp_st["planes"]
                if p["cells"] < 1:
                    tp_errs.append(f"cells={p['cells']} < 1")
                if p["deg_q16"] <= 0:
                    tp_errs.append(f"deg_q16={p['deg_q16']} <= 0")
                if p["otp_refused"] != 0:
                    tp_errs.append(f"otp_refused={p['otp_refused']} != 0")
            baseline_enforced = bool(args.card)
            if baseline_enforced and mibps < min_mibps:
                tp_errs.append(
                    f"throughput {mibps:.3f} MiB/s < floor {min_mibps:.3f} MiB/s "
                    f"(baseline {args.baseline_mibps:.2f}, max regression {args.max_regression_pct:.1f}%)"
                )
            throughput_ok = not tp_errs
            throughput_report = {
                "status": "PASS" if throughput_ok else "FAIL",
                "passed": throughput_ok,
                "errors": tp_errs,
                "card_mode": primary_cli.card_arg,
                "n_bytes": tp_bytes,
                "actual_mib": round(actual_mib, 4),
                "stream_sha256": hashlib.sha256(tp_raw).hexdigest()[:16],
                "gen_s": round(t_gen, 4),
                "hear_s": round(hear_s, 4),
                "mibps": round(mibps, 4),
                "baseline_mibps": args.baseline_mibps,
                "max_regression_pct": args.max_regression_pct,
                "min_allowed_mibps": round(min_mibps, 4),
                "regression_pct": round(regression_pct, 2),
                "baseline_enforced": baseline_enforced,
                "telemetry": tp_st,
            }

    parity_ok = (not args.parity) or (parity_failures == 0)
    all_required_ok = (required_passed == required_total) and (otp_false_cells == 0)
    overall_pass = all_required_ok and parity_ok and throughput_ok

    report = {
        "panel": "blind_bitstream_panel",
        "version": PANEL_VERSION,
        "binary": os.path.abspath(args.bin),
        "card_mode": primary_cli.card_arg,
        "parity_enabled": bool(args.parity),
        "elf_src": args.elf_src,
        "elapsed_s": round(time.monotonic() - t0, 3),
        "overall_status": "PASS" if overall_pass else "FAIL",
        "overall_pass": overall_pass,
        "summary": {
            "required_passed": required_passed,
            "required_total": required_total,
            "otp_false_cells": otp_false_cells,
            "parity_failures": parity_failures if args.parity else None,
            "throughput_passed": throughput_ok if throughput_report is not None else None,
        },
        "cases": case_rows,
        "throughput": throughput_report,
    }
    return (0 if overall_pass else 2), report


# ---------------------------------------------------------------------------
# Terminal & Markdown Formatting
# ---------------------------------------------------------------------------

def print_panel_table(report: Dict) -> None:
    par_tag = " +parity(CPU==GPU)" if report["parity_enabled"] else ""
    print(
        f"=== blind_bitstream_panel {report['version']} [{report['overall_status']}] "
        f"({report['card_mode']}{par_tag}, {report['elapsed_s']:.2f}s) ==="
    )
    hdr = (
        f"{'case':<21s} {'bytes':>6s} {'hear_s':>6s} {'cells':>5s} {'w*':>3s} {'delta':>5s} "
        f"{'arch':>6s} {'padic':>6s} {'i3':>6s} {'dh':>6s} {'deg':>6s} {'otp':>3s}"
    )
    if report["parity_enabled"]:
        hdr += f" {'eq':>3s}"
    hdr += f" {'stat':>4s}  note"
    print(hdr)

    for row in report["cases"]:
        st = row["telemetry"]
        p = st["planes"]
        hear_s = st["timings_s"]["hear"]
        line = (
            f"{row['case_id']:<21s} {row['n_bytes']:6d} {hear_s:6.2f} {p['cells']:5d} "
            f"{p['w_star']:3d} {p['delta']:5d} {p['arch_q16']:6d} {p['padic_q16']:6d} "
            f"{p['i3_q16']:6d} {p['dh_q16']:6d} {p['deg_q16']:6d} {p['otp_refused']:3d}"
        )
        if report["parity_enabled"]:
            eq = "YES" if (row["parity"] and row["parity"]["bit_exact"]) else "NO"
            line += f" {eq:>3s}"
        line += f" {row['status']:>4s}  {row['note']}"
        print(line)
        if row["errors"]:
            print(f"    FAIL: {'; '.join(row['errors'])}")
        if row["parity"] and not row["parity"]["bit_exact"]:
            print(f"    PARITY CPU: {row['parity']['cpu_planes_raw']}")
            print(f"    PARITY GPU: {row['parity']['gpu_planes_raw']}")

    tp = report.get("throughput")
    if tp is not None:
        p = tp["telemetry"]["planes"]
        enf = "enforced" if tp["baseline_enforced"] else "cpu-info"
        print(
            f"  throughput [{tp['status']}]: {tp['actual_mib']:.2f} MiB in {tp['hear_s']:.3f}s = "
            f"{tp['mibps']:.3f} MiB/s (baseline {tp['baseline_mibps']:.2f}, floor {tp['min_allowed_mibps']:.3f}, "
            f"{enf}) | cells={p['cells']} w*={p['w_star']} deg={p['deg_q16']} otp_ref={p['otp_refused']}"
        )
        if tp["errors"]:
            print(f"    THROUGHPUT FAIL: {'; '.join(tp['errors'])}")

    sm = report["summary"]
    print(
        f"  summary: required={sm['required_passed']}/{sm['required_total']} "
        f"otp_false_cells={sm['otp_false_cells']} "
        f"parity_failures={sm['parity_failures']} "
        f"overall={report['overall_status']}"
    )


def format_markdown(report: Dict) -> str:
    if report.get("mode") == "self_test_generators":
        lines = [
            f"# Blind Bit-Stream Generator Self-Test ({report['version']})",
            "",
            f"- Status: **{'PASS' if report['all_passed'] else 'FAIL'}**",
            f"- Zero PRNG verified: `{report['zero_prng_verified']}`",
            "",
            "| Case | Modality | Bytes | SHA-256 | p1 | H4 | H8 | H16 | dH8(4K) | arch8@1 | arch16@1 | v2@4 | Status |",
            "|---|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---|",
        ]
        for g in report["generators"]:
            s = g["stats"]
            lines.append(
                f"| `{g['case_id']}` | `{g['modality']}` | {s['n_bytes']} | `{s['sha256'][:12]}` "
                f"| {s['p1']:.4f} | {s['h4']:.3f} | {s['h8']:.3f} | {s['h16']:.3f} | {s['dh8_win4k']:.3f} "
                f"| {s['arch8_lag1']:+.3f} | {s['arch16_lag1']:+.3f} | {s['v2_u8_lag4']:.2f} "
                f"| **{'PASS' if g['passed'] else 'FAIL'}** |"
            )
        lines.append("")
        return "\n".join(lines)

    sm = report["summary"]
    lines = [
        f"# Phase {report['version']} 6-Modality Blind Bit-Stream Panel Report",
        "",
        f"- Overall: **{report['overall_status']}** (`{sm['required_passed']}/{sm['required_total']}` required gates, OTP false cells: `{sm['otp_false_cells']}`)",
        f"- Binary: `{report['binary']}`",
        f"- Entry door: `new -> hear -> status` (`{report['card_mode']}`, parity=`{report['parity_enabled']}`, elapsed=`{report['elapsed_s']:.2f}s`)",
        "",
        "## Modality & Control Gates",
        "",
    ]
    if report["parity_enabled"]:
        lines.append("| Case | Modality | Bytes | Hear (s) | cells | w* | delta | arch_q16 | padic_q16 | i3_q16 | dh_q16 | deg_q16 | otp_ref | CPU==GPU | Status | Note |")
        lines.append("|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|---|")
    else:
        lines.append("| Case | Modality | Bytes | Hear (s) | cells | w* | delta | arch_q16 | padic_q16 | i3_q16 | dh_q16 | deg_q16 | otp_ref | Status | Note |")
        lines.append("|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|")

    for row in report["cases"]:
        st = row["telemetry"]
        p = st["planes"]
        cols = [
            f"`{row['case_id']}`",
            f"`{row['modality']}`",
            str(row["n_bytes"]),
            f"{st['timings_s']['hear']:.3f}",
            str(p["cells"]),
            str(p["w_star"]),
            str(p["delta"]),
            str(p["arch_q16"]),
            str(p["padic_q16"]),
            str(p["i3_q16"]),
            str(p["dh_q16"]),
            str(p["deg_q16"]),
            str(p["otp_refused"]),
        ]
        if report["parity_enabled"]:
            eq = "PASS" if (row["parity"] and row["parity"]["bit_exact"]) else "FAIL"
            cols.append(f"**{eq}**")
        note = row["note"]
        if row["errors"]:
            note = f"{note}; FAIL: {'; '.join(row['errors'])}"
        cols.extend([f"**{row['status']}**", note])
        lines.append("| " + " | ".join(cols) + " |")

    tp = report.get("throughput")
    if tp is not None:
        p = tp["telemetry"]["planes"]
        lines.extend([
            "",
            "## Throughput Benchmark",
            "",
            f"- Status: **{tp['status']}** (`{tp['card_mode']}`, baseline enforced: `{tp['baseline_enforced']}`)",
            f"- Stream: `{tp['actual_mib']:.2f} MiB` (`{tp['n_bytes']} B`, `sha256={tp['stream_sha256']}`)",
            f"- Wall time (`athena hear`): `{tp['hear_s']:.4f}s` -> **`{tp['mibps']:.3f} MiB/s`** "
            f"(baseline `{tp['baseline_mibps']:.2f} MiB/s`, min allowed `{tp['min_allowed_mibps']:.3f} MiB/s`, "
            f"regression `{tp['regression_pct']:+.2f}%`)",
            f"- Planes: `cells={p['cells']} w_star={p['w_star']} delta={p['delta']} dh_q16={p['dh_q16']} deg_q16={p['deg_q16']} otp_refused={p['otp_refused']}`",
        ])
        if tp["errors"]:
            lines.append(f"- Errors: `{'; '.join(tp['errors'])}`")

    lines.append("")
    return "\n".join(lines)


def _write_outputs(report: Dict, out_json: Optional[str], out_md: Optional[str]) -> None:
    if out_json:
        parent = os.path.dirname(os.path.abspath(out_json))
        if parent:
            os.makedirs(parent, exist_ok=True)
        with open(out_json, "w", encoding="utf-8") as f:
            json.dump(report, f, indent=2)
            f.write("\n")
        print(f"  wrote JSON: {out_json}")
    if out_md:
        parent = os.path.dirname(os.path.abspath(out_md))
        if parent:
            os.makedirs(parent, exist_ok=True)
        with open(out_md, "w", encoding="utf-8") as f:
            f.write(format_markdown(report))
        print(f"  wrote MD:   {out_md}")


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------

def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description="Phase v5.3 6-Modality Blind Bit-Stream Evaluation Panel (pure stdlib, zero PRNG)."
    )
    ap.add_argument("--bin", default="./build/athena", help="Path to athena binary (default: ./build/athena)")
    ap.add_argument("--card", action="store_true", help="Use real GPU `card` instead of CPU `card=here`")
    ap.add_argument(
        "--parity",
        action="store_true",
        help="Run both CPU (card=here) and GPU (card) and assert bit-exact `planes:` line equality on every case",
    )
    ap.add_argument(
        "--throughput-mib",
        type=float,
        default=0.0,
        help="Run deterministic N MiB mixed multi-modality throughput benchmark (default: 0 = off)",
    )
    ap.add_argument(
        "--baseline-mibps",
        type=float,
        default=DEFAULT_BASELINE_MIBPS,
        help=f"Throughput baseline in MiB/s for GPU regression check (default: {DEFAULT_BASELINE_MIBPS})",
    )
    ap.add_argument(
        "--max-regression-pct",
        type=float,
        default=DEFAULT_MAX_REGRESSION_PCT,
        help=f"Maximum allowed throughput regression %% vs baseline when --card is set (default: {DEFAULT_MAX_REGRESSION_PCT})",
    )
    ap.add_argument(
        "--elf-src",
        default=None,
        help="Optional ELF binary (or raw code file) from which to read a 16 KiB .text slice for raw_elf_code",
    )
    ap.add_argument(
        "--only",
        default=None,
        help="Optional comma-separated subset of case IDs to run",
    )
    ap.add_argument("--timeout", type=int, default=300, help="Per-CLI invocation timeout in seconds (default: 300)")
    ap.add_argument("--out", default=None, help="Optional JSON report output path")
    ap.add_argument("--md", default=None, help="Optional Markdown summary output path")
    ap.add_argument(
        "--self-test-generators",
        action="store_true",
        help="Verify generator exact lengths, histograms, invariants, and zero-PRNG determinism without running athena",
    )
    return ap


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = build_arg_parser()
    args = ap.parse_args(argv)

    if args.self_test_generators:
        ok, report = run_self_test_generators(elf_src=args.elf_src)
        print_self_test_table(report)
        _write_outputs(report, args.out, args.md)
        return 0 if ok else 2

    if not os.path.isfile(args.bin):
        print(f"error: athena binary not found: {args.bin}", file=sys.stderr)
        return 1

    try:
        rc, report = run_panel(args)
    except Exception as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1

    print_panel_table(report)
    _write_outputs(report, args.out, args.md)
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
