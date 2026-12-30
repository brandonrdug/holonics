#!/usr/bin/env python3
"""Deterministic zero-private-data 6-probe codec-invariant functional shape & interpreter panel.

Pure Python 3 stdlib only. Zero PRNG / random seeds: all splits, orders, ciphers,
and multi-digit / nested / code samples use exact deterministic integer arithmetic.

Drives any `build/athena` binary via its CLI (`new`, `hear`, `status`, `say`) and
emits machine-readable JSON plus a concise human-readable summary table.

Probes:
  1. codec_matrix         7-codec equivalence matrix (abelian mod 5/10, carry, D4, S3, reg)
  2. byte_cipher          Bijective S_256 derangements sigma_1 (ASCII) and sigma_2 (raw-byte)
  3. cross_codec_transfer Zero-shot k-anchor transfer (k in {2, 4, 8}) from c1/c3 to held-out codecs
  4. cut_sr               Stimulus-vs-response cut probe (open trigger vs pre-trigger)
  5. dyck_multi_op        Multi-op & Dyck nesting probe on unseen tuples
  6. code_non_abelian     Non-abelian `def` decomposition/recomposition + swapped register traces
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Dict, List, Optional, Sequence, Tuple


CODEC_NAMES: Tuple[str, ...] = (
    "c1_infix",
    "c2_spaced",
    "c3_call_eq",
    "c4_call_arrow",
    "c5_call_nl",
    "c6_postfix",
    "c7_reg",
)

EPS = 1e-9


# ---------------------------------------------------------------------------
# Deterministic finite algebra (S_3, D_4, mod B) — zero randomness
# ---------------------------------------------------------------------------

S3_PERMS: Tuple[Tuple[int, int, int], ...] = (
    (0, 1, 2),  # 0: e
    (1, 2, 0),  # 1: (0 1 2)
    (2, 0, 1),  # 2: (0 2 1)
    (1, 0, 2),  # 3: (0 1)
    (0, 2, 1),  # 4: (1 2)
    (2, 1, 0),  # 5: (0 2)
)
S3_INDEX: Dict[Tuple[int, int, int], int] = {p: i for i, p in enumerate(S3_PERMS)}


def s3_mul(a: int, b: int) -> int:
    """Composition (a o b)(x) = a[b[x]] in S_3 (non-abelian, order 6)."""
    pa, pb = S3_PERMS[a], S3_PERMS[b]
    return S3_INDEX[(pa[pb[0]], pa[pb[1]], pa[pb[2]])]


def d4_mul(a: int, b: int) -> int:
    """Dihedral group D_4 (order 8): elem = 4*s + r, represents r^r_k * s^s_k with s*r = r^3*s."""
    sa, ra = divmod(a, 4)
    sb, rb = divmod(b, 4)
    if sa == 0:
        return 4 * sb + ((ra + rb) % 4)
    return 4 * (1 - sb) + ((ra - rb) % 4)


def op_apply(op_name: str, a: int, b: int) -> int:
    if op_name == "add5":
        return (a + b) % 5
    if op_name == "sub5":
        return (a - b) % 5
    if op_name == "add6":
        return (a + b) % 6
    if op_name == "sub6":
        return (a - b) % 6
    if op_name == "add":
        return (a + b) % 10
    if op_name == "sub":
        return (a - b) % 10
    if op_name == "s3":
        return s3_mul(a % 6, b % 6)
    if op_name == "d4":
        return d4_mul(a % 8, b % 8)
    if op_name == "add8":
        return (a + b) % 8
    if op_name == "sub8":
        return (a - b) % 8
    if op_name == "add_raw":
        return a + b
    raise ValueError(f"unknown op: {op_name}")


def op_infix_sym(op_name: str) -> str:
    return {
        "add5": "^",
        "sub5": "~",
        "add6": "%",
        "sub6": "/",
        "add": "&",
        "sub": "!",
        "s3": "#",
        "d4": "@",
        "add8": "*",
        "sub8": ";",
        "add_raw": "+",
    }[op_name]


def op_reg_sym(op_name: str) -> str:
    return {
        "add5": "ADD5",
        "sub5": "SUB5",
        "add6": "ADD6",
        "sub6": "SUB6",
        "add": "ADD",
        "sub": "SUB",
        "s3": "S3M",
        "d4": "D4M",
        "add8": "ADD8",
        "sub8": "SUB8",
        "add_raw": "ADDC",
    }[op_name]


def coprime_order(items: Sequence, stride: int) -> List:
    """Exact deterministic coprime-stride permutation (no PRNG)."""
    n = len(items)
    if n <= 1:
        return list(items)
    step = stride % n
    if step == 0:
        step = 1
    while _gcd(step, n) != 1:
        step = (step + 1) % n or 1
    return [items[(i * step) % n] for i in range(n)]


def _gcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return a


def format_equation(codec: str, op_name: str, a: int, b: int) -> Tuple[bytes, bytes, bytes, Tuple[bytes, ...]]:
    """Return (train_line, open_prompt, expected_answer, accepted_pre_responses) for a codec."""
    c = op_apply(op_name, a, b)
    sa, sb, sc = str(a), str(b), str(c)
    sym = op_infix_sym(op_name)
    reg = op_reg_sym(op_name)
    if codec == "c1_infix":
        pr_pre = f"{sa}{sym}{sb}"
        pr_open = f"{pr_pre}="
        line = f"{pr_open}{sc}\n"
        pre_ok = (f"={sc}", f"{pr_open}{sc}")
    elif codec == "c2_spaced":
        pr_pre = f"{sa} {sym} {sb}"
        pr_open = f"{pr_pre} = "
        line = f"{pr_open}{sc}\n"
        pre_ok = (f" = {sc}", f"= {sc}", f"{pr_open}{sc}")
    elif codec == "c3_call_eq":
        pr_pre = f"{op_name}({sa},{sb})"
        pr_open = f"{pr_pre} = "
        line = f"{pr_open}{sc}\n"
        pre_ok = (f" = {sc}", f"= {sc}", f"{pr_open}{sc}")
    elif codec == "c4_call_arrow":
        pr_pre = f"{op_name}({sa},{sb})"
        pr_open = f"{pr_pre} -> "
        line = f"{pr_open}{sc}\n"
        pre_ok = (f" -> {sc}", f"->{sc}", f"{pr_open}{sc}")
    elif codec == "c5_call_nl":
        pr_pre = f"{op_name}({sa},{sb})"
        pr_open = f"{pr_pre}\n"
        line = f"{pr_open}{sc}\n\n"
        pre_ok = (f"\n{sc}", f"{pr_open}{sc}")
    elif codec == "c6_postfix":
        pr_pre = f"{sa} {sb} {op_name}"
        pr_open = f"{pr_pre} -> "
        line = f"{pr_open}{sc}\n"
        pre_ok = (f" -> {sc}", f"->{sc}", f"{pr_open}{sc}")
    elif codec == "c7_reg":
        pr_pre = f"r0={sa} r1={sb} | {reg} r2 r0 r1"
        pr_open = f"{pr_pre} -> r2="
        line = f"{pr_open}{sc}\n"
        pre_ok = (f" -> r2={sc}", f"->r2={sc}", f"{pr_open}{sc}")
    else:
        raise ValueError(f"unknown codec: {codec}")
    return (
        line.encode("ascii"),
        pr_open.encode("ascii"),
        sc.encode("ascii"),
        tuple(x.encode("ascii") for x in pre_ok),
    )


# ---------------------------------------------------------------------------
# Deterministic bijective S_256 byte derangements (zero fixed points)
# ---------------------------------------------------------------------------

def _assert_derangement(perm: List[int], name: str) -> None:
    if len(perm) != 256 or len(set(perm)) != 256:
        raise AssertionError(f"{name} is not a bijection on 0..255")
    if any(perm[i] == i for i in range(256)):
        raise AssertionError(f"{name} has a fixed point")


def _swap_avoiding(perm: List[int], src_bytes: Sequence[int], forbidden: set, prefer_pool: Sequence[int]) -> None:
    """Apply disjoint transpositions on output values so src_bytes never map into forbidden."""
    inv = [0] * 256
    for k, v in enumerate(perm):
        inv[v] = k
    src_set = set(src_bytes)
    pool_iter = [c for c in prefer_pool if c not in forbidden]
    used_spare: set = set()
    for b in sorted(src_set):
        cur = perm[b]
        if cur not in forbidden:
            continue
        # Pick an image c in pool_iter whose preimage is NOT in src_set and avoids fixed points.
        for c in pool_iter:
            if c in used_spare or c == b:
                continue
            other = inv[c]
            if other in src_set or other == cur:
                continue
            perm[b], perm[other] = c, cur
            inv[c], inv[cur] = b, other
            used_spare.add(c)
            break
        else:
            raise RuntimeError(f"could not relocate byte {b}")


def make_sigma1_printable(corpus_bytes: Sequence[int]) -> bytes:
    """True S_256 derangement mapping every corpus byte (incl. '\\n', ' ', ops, digits)
    strictly into printable ASCII [32..126] \\ {'\\\\'} so CODEC_SYMBOLIC routes cleanly."""
    # Base derangement: exact affine bijection p(b) = (131*b + 97) & 255 (no fixed points).
    perm = [(131 * b + 97) & 255 for b in range(256)]
    # First map all corpus bytes into printable ASCII excluding '\\' (92), preserving bijection.
    printable = [c for c in range(32, 127) if c != 92]
    src_unique = sorted(set(corpus_bytes))
    if len(src_unique) > len(printable):
        raise ValueError(f"corpus alphabet too large ({len(src_unique)}) for printable pool ({len(printable)})")
    # Build deterministic derangement mapping src_unique -> distinct printable bytes (no fixed points).
    # Rotate printable pool by coprime stride to ensure every byte changes.
    rot = coprime_order(printable, 37)
    inv = [0] * 256
    for k, v in enumerate(perm):
        inv[v] = k
    locked_img: set = set()
    locked_src: set = set()
    rot_idx = 0
    for b in src_unique:
        while rot_idx < len(rot) and (rot[rot_idx] == b or rot[rot_idx] in locked_img):
            rot_idx += 1
        c = rot[rot_idx]
        rot_idx += 1
        cur_b = perm[b]
        other = inv[c]
        if other == b:
            locked_img.add(c)
            locked_src.add(b)
            continue
        # Ensure swapping doesn't introduce a fixed point at `other`.
        if cur_b == other:
            # Find one unlocked spare target outside locked_img and != other, != b.
            for sp in range(256):
                if sp in locked_img or sp == cur_b or sp == c or sp == other:
                    continue
                third = inv[sp]
                if third in locked_src or third == b or third == other or third == cur_b:
                    continue
                # 3-cycle: b->c, other->sp, third->cur_b
                perm[b], perm[other], perm[third] = c, sp, cur_b
                inv[c], inv[sp], inv[cur_b] = b, other, third
                break
            else:
                raise RuntimeError(f"could not resolve 2-cycle fixed point for byte {b}")
        else:
            perm[b], perm[other] = c, cur_b
            inv[c], inv[cur_b] = b, other
        locked_img.add(c)
        locked_src.add(b)
    _assert_derangement(perm, "sigma_1")
    for b in src_unique:
        if not (32 <= perm[b] <= 126 and perm[b] != 92):
            raise AssertionError(f"sigma_1 mapped corpus byte {b} to non-printable {perm[b]}")
    return bytes(perm)


def make_sigma2_raw(corpus_bytes: Sequence[int]) -> bytes:
    """True S_256 derangement sending corpus bytes across control AND high non-UTF-8 bytes.
    Only avoids {0x00, 0x0d, 0x5c} on corpus alphabet so `athena say` CLI transport stays lossless."""
    perm = [(131 * b + 97) & 255 for b in range(256)]
    _swap_avoiding(perm, corpus_bytes, {0, 13, 92}, list(range(128, 256)) + list(range(16, 127)))
    _assert_derangement(perm, "sigma_2")
    for b in set(corpus_bytes):
        if perm[b] in (0, 13, 92):
            raise AssertionError(f"sigma_2 hit transport-reserved byte {perm[b]}")
    return bytes(perm)


def make_sigma_full() -> bytes:
    """Unrestricted deterministic S_256 derangement over all 256 byte values (no reserved bytes)."""
    perm = [(131 * b + 97) & 255 for b in range(256)]
    _assert_derangement(perm, "sigma_full")
    return bytes(perm)


def apply_cipher(data: bytes, sigma: bytes) -> bytes:
    return data.translate(sigma)


# ---------------------------------------------------------------------------
# `athena` CLI transport helpers (handles `\0..\7` pixel escapes & `\n`)
# ---------------------------------------------------------------------------

def encode_say_prompt(raw: bytes) -> bytes:
    """Encode arbitrary prompt bytes for `athena say` stdin (no NUL/CR/backslash-escape collisions)."""
    out = bytearray()
    for b in raw:
        if b < 8:
            out.extend(f"\\{b}".encode("ascii"))
        elif b == 10:
            out.extend(b"\\n")
        else:
            out.append(b)
    return bytes(out)


def decode_say_reply(line: bytes) -> bytes:
    """Decode one line emitted by `athena say` (reversing `\\0..7` and `\\n` escapes)."""
    out = bytearray()
    i = 0
    n = len(line)
    while i < n:
        if line[i] == 92 and i + 1 < n:
            nxt = line[i + 1]
            if 48 <= nxt <= 55:
                out.append(nxt - 48)
                i += 2
                continue
            if nxt == 110:  # 'n'
                out.append(10)
                i += 2
                continue
        out.append(line[i])
        i += 1
    return bytes(out)


class AthenaCLI:
    def __init__(self, binary: str, use_card: bool = False, beam: int = 0, timeout: int = 120):
        self.binary = os.path.abspath(binary)
        self.use_card = use_card
        self.beam = beam
        self.timeout = timeout

    def _card_arg(self) -> str:
        return "card" if self.use_card else "card=here"

    def _run(self, args: List[str], stdin_bytes: Optional[bytes] = None) -> subprocess.CompletedProcess:
        cmd = [self.binary] + args + [self._card_arg()]
        return subprocess.run(cmd, input=stdin_bytes, capture_output=True, timeout=self.timeout)

    def new(self, state_dir: str) -> None:
        p = self._run(["new", state_dir])
        if p.returncode != 0:
            raise RuntimeError(f"athena new failed: {p.stderr.decode('utf-8', 'replace')}")

    def hear(self, state_dir: str, files: Sequence[str]) -> str:
        p = self._run(["hear", state_dir] + list(files))
        if p.returncode != 0:
            raise RuntimeError(f"athena hear failed: {p.stderr.decode('utf-8', 'replace')}")
        return p.stderr.decode("utf-8", "replace")

    def status_raw(self, state_dir: str) -> str:
        p = self._run(["status", state_dir])
        if p.returncode != 0:
            raise RuntimeError(f"athena status failed: {p.stderr.decode('utf-8', 'replace')}")
        return p.stdout.decode("utf-8", "replace")

    def status(self, state_dir: str) -> Dict:
        raw = self.status_raw(state_dir)
        state_path = os.path.join(state_dir, "state")
        state_bytes = os.path.getsize(state_path) if os.path.exists(state_path) else 0
        return parse_status(raw, state_bytes)

    def say_batch(self, state_dir: str, prompts: Sequence[bytes]) -> List[bytes]:
        if not prompts:
            return []
        args = ["say", state_dir]
        if self.beam > 1:
            args.append(f"beam={self.beam}")
        payload = b"\n".join(encode_say_prompt(pr) for pr in prompts) + b"\n"
        p = self._run(args, stdin_bytes=payload)
        if p.returncode != 0:
            raise RuntimeError(f"athena say failed: {p.stderr.decode('utf-8', 'replace')}")
        raw_lines = p.stdout.split(b"\n")
        if raw_lines and raw_lines[-1] == b"":
            raw_lines.pop()
        while len(raw_lines) < len(prompts):
            raw_lines.append(b"")
        return [decode_say_reply(ln) for ln in raw_lines[: len(prompts)]]

    def geom(self, state_dir: str, label: str, passage_file: Optional[str] = None) -> Dict:
        args = ["geom", state_dir, label]
        if passage_file:
            args.append(passage_file)
        p = self._run(args)
        if p.returncode != 0:
            raise RuntimeError(f"athena geom failed: {p.stderr.decode('utf-8', 'replace')}")
        return parse_geom_tsv(p.stdout.decode("utf-8", "replace"))


def parse_status(text: str, state_bytes: int) -> Dict:
    """Parse both current v4.A `athena status` and upcoming v4.B `shape:` line gracefully."""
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
        "lv1_ports": 0,
        "lv1_units": 0,
        "cosets": 0,
        "coset_anchors": 0,
        "coset_units": 0,
        "coset_surplus_q16": 0,
        "joint_frames": 0,
        "joint_laws_perm": 0,
        "joint_laws_alu": 0,
        "joint_laws_action": 0,
        "joint_laws_tmpl": 0,
        "joint_hits": 0,
        "joint_tries": 0,
        "codec_sym_bytes": 0,
        "codec_sen_bytes": 0,
        "codec_bin_bytes": 0,
        "binder_units": 0,
        "binder_settled": 0,
        "resonance_enabled": False,
        "resonance_sheets": 0,
        "shape_line_present": False,
        "shape_raw": None,
        "shape_id": None,
        "shape_fields": {},
    }
    for line in text.splitlines():
        if line.startswith("athena ") and ": " in line:
            m = re.search(r":\s*([^,]+),\s*made with", line)
            if m:
                info["format"] = m.group(1).strip()
        elif line.startswith("heard:"):
            m = re.search(r"(\d+)\s+segments,\s+(\d+)\s+octets", line)
            if m:
                info["heard_segments"] = int(m.group(1))
                info["heard_octets"] = int(m.group(2))
        elif line.startswith("level 0:") and "pixel_ports" in line:
            m = re.search(r"(\d+)\s+vertices,\s+(\d+)\s+ports,\s+(\d+)\s+units,\s+(\d+)\s+pixel_ports", line)
            if m:
                info["lv0_vertices"] = int(m.group(1))
                info["lv0_ports"] = int(m.group(2))
                info["lv0_units"] = int(m.group(3))
                info["pixel_ports"] = int(m.group(4))
        elif line.startswith("level 1:") and "ports" in line:
            m = re.search(r"(\d+)\s+vertices,\s+(\d+)\s+ports,\s+(\d+)\s+units", line)
            if m:
                info["lv1_vertices"] = int(m.group(1))
                info["lv1_ports"] = int(m.group(2))
                info["lv1_units"] = int(m.group(3))
        elif line.startswith("counters:"):
            m = re.search(r"binder:\s*(\d+)\s+units heard whole,\s*settled\s*(\d+)", line)
            if m:
                info["binder_units"] = int(m.group(1))
                info["binder_settled"] = int(m.group(2))
        elif line.startswith("resonance:"):
            info["resonance_enabled"] = "enabled" in line
            m = re.search(r"sheets=(\d+)", line)
            if m:
                info["resonance_sheets"] = int(m.group(1))
        elif line.startswith("cosets:"):
            m = re.search(r"(\d+)\s+leaves,\s+(\d+)\s+anchors,\s+(\d+)\s+units mapped,\s+surplus\s+(\d+)", line)
            if m:
                info["cosets"] = int(m.group(1))
                info["coset_anchors"] = int(m.group(2))
                info["coset_units"] = int(m.group(3))
                info["coset_surplus_q16"] = int(m.group(4))
        elif line.startswith("joint:"):
            for k, field in (
                ("frames", "joint_frames"),
                ("laws_perm", "joint_laws_perm"),
                ("laws_alu", "joint_laws_alu"),
                ("laws_action", "joint_laws_action"),
                ("laws_tmpl", "joint_laws_tmpl"),
                ("hits", "joint_hits"),
                ("tries", "joint_tries"),
            ):
                m = re.search(rf"{k}=(\d+)", line)
                if m:
                    info[field] = int(m.group(1))
        elif line.startswith("organs:"):
            m = re.search(r"codec sym=(\d+)\s+sen=(\d+)\s+bin=(\d+)", line)
            if m:
                info["codec_sym_bytes"] = int(m.group(1))
                info["codec_sen_bytes"] = int(m.group(2))
                info["codec_bin_bytes"] = int(m.group(3))
        elif line.startswith("shape:") or line.startswith("shape "):
            # Forward-compatible parser for upcoming v4.B `shape:` telemetry line.
            info["shape_line_present"] = True
            info["shape_raw"] = line.strip()
            for km in re.finditer(r"([A-Za-z0-9_]+)=([^\s,;]+)", line):
                key, val = km.group(1), km.group(2)
                info["shape_fields"][key] = val
            for id_key in ("shape_id", "id", "sig", "signature", "class"):
                if id_key in info["shape_fields"]:
                    info["shape_id"] = info["shape_fields"][id_key]
                    break
    return info


def parse_geom_tsv(text: str) -> Dict:
    out: Dict = {}
    for line in text.splitlines():
        parts = line.split("\t")
        if len(parts) < 3:
            continue
        tag = parts[0]
        kv: Dict[str, str] = {}
        for p in parts[2:]:
            if "=" in p:
                k, v = p.split("=", 1)
                kv[k] = v
        if tag in ("GEOM_HODGE", "GEOM_KUNNETH", "GEOM_ZETA"):
            key = f"{tag}_{parts[2]}"
            out[key] = kv
        elif tag == "GEOM_SHELL":
            out.setdefault("GEOM_SHELL", []).append(kv)
        elif tag == "GEOM_CONSTIT":
            out.setdefault("GEOM_CONSTIT", []).append(kv)
        else:
            out[tag] = kv
    return out


# ---------------------------------------------------------------------------
# Answer scoring helpers
# ---------------------------------------------------------------------------

def extract_token(reply: bytes, stop_bytes: Sequence[bytes]) -> bytes:
    """Slice emitted reply up to the earliest boundary byte/delimiter."""
    cut = len(reply)
    for sb in stop_bytes:
        idx = reply.find(sb)
        if idx != -1 and idx < cut:
            cut = idx
    return reply[:cut]


def score_open_answer(reply: bytes, expected: bytes, boundary_bytes: Sequence[bytes]) -> Tuple[bool, bytes]:
    """Exact match on direct answer immediately after open trigger (must NOT echo trigger)."""
    got = extract_token(reply, boundary_bytes)
    return got == expected, got


def score_open_cipher(reply: bytes, expected_cipher: bytes, sep_cipher: bytes) -> Tuple[bool, bytes]:
    """Ciphered open-trigger exact match up to ciphered newline/space delimiter."""
    got = extract_token(reply, (sep_cipher,))
    return got == expected_cipher, got


def is_echo(reply: bytes, prompt_pre: bytes, expected: bytes, sigma: Optional[bytes] = None) -> bool:
    """Detect whether an open-trigger response mistakenly echoed the stimulus or operator."""
    if not reply:
        return False
    if reply.startswith(expected):
        return False
    if prompt_pre and prompt_pre[: min(len(prompt_pre), 3)] in reply[: len(prompt_pre) + 4]:
        return True
    markers = (b"+", b"-", b"=", b"(", b")", b"->")
    if sigma is not None:
        markers = tuple(apply_cipher(m, sigma) for m in markers)
    if any(ch in reply[: min(len(reply), 8)] for ch in markers):
        return True
    return False


# ---------------------------------------------------------------------------
# Deterministic datasets for all 6 probes
# ---------------------------------------------------------------------------

def build_table_splits() -> Dict[str, Tuple[List[Tuple[str, int, int]], List[Tuple[str, int, int]]]]:
    """Build exact deterministic train/test splits for mod 5, mod 10, S_3, D_4, and 2-3-digit carry."""
    # mod 5: 25 pairs -> 20 train, 5 test
    m5_tr, m5_te = [], []
    for op in ("add5", "sub5"):
        for a in range(5):
            for b in range(5):
                item = (op, a, b)
                if (7 * a + 11 * b) % 5 == 0:
                    m5_te.append(item)
                else:
                    m5_tr.append(item)

    # mod 10: 100 pairs -> 80 train, 20 test
    m10_tr, m10_te = [], []
    for op in ("add", "sub"):
        for a in range(10):
            for b in range(10):
                item = (op, a, b)
                if (3 * a + 7 * b) % 5 == 0:
                    m10_te.append(item)
                else:
                    m10_tr.append(item)

    # S_3: 36 pairs -> 28 train, 8 test (includes non-commuting pairs!)
    s3_tr, s3_te = [], []
    for a in range(6):
        for b in range(6):
            item = ("s3", a, b)
            if (a * 5 + b * 7) % 9 in (0, 4):
                s3_te.append(item)
            else:
                s3_tr.append(item)

    # D_4: 64 pairs -> 48 train, 16 test (includes non-commuting pairs!)
    d4_tr, d4_te = [], []
    for a in range(8):
        for b in range(8):
            item = ("d4", a, b)
            if (a * 3 + b * 5) % 4 == 0:
                d4_te.append(item)
            else:
                d4_tr.append(item)

    # Multi-digit 2-3-digit carry (exact Weyl schedule)
    carry_tr = []
    for i in range(40):
        a = 10 + ((i * 23 + 7) % 89)
        b = 10 + ((i * 31 + 13) % 89)
        carry_tr.append(("add_raw", a, b))
    # OOD carry test: unseen 2-digit carry-crossing and 3-digit carry pairs
    carry_te = [
        ("add_raw", 58, 47),
        ("add_raw", 99, 1),
        ("add_raw", 76, 85),
        ("add_raw", 129, 84),
        ("add_raw", 289, 176),
        ("add_raw", 347, 258),
        ("add_raw", 495, 506),
        ("add_raw", 618, 297),
    ]

    return {
        "mod5": (coprime_order(m5_tr, 13), m5_te),
        "mod10": (coprime_order(m10_tr, 37), m10_te),
        "s3": (coprime_order(s3_tr, 11), s3_te),
        "d4": (coprime_order(d4_tr, 17), d4_te),
        "carry": (coprime_order(carry_tr, 13), carry_te),
    }


def render_codec_corpus(codec: str, splits: Dict, repeats: int = 2) -> bytes:
    """Render deterministic training stream for one codec (zero test leakage)."""
    lines: List[bytes] = []
    all_train = (
        splits["mod5"][0]
        + splits["mod10"][0]
        + splits["s3"][0]
        + splits["d4"][0]
        + splits["carry"][0]
    )
    for r in range(repeats):
        ordered = coprime_order(all_train, 29 + r * 14)
        for op, a, b in ordered:
            ln, _, _, _ = format_equation(codec, op, a, b)
            lines.append(ln)
    return b"".join(lines)


def build_dyck_cases() -> Tuple[List[Tuple[str, str, int, int, int, int]], List[Tuple[str, str, int, int, int, int]]]:
    """Build multi-op & Dyck nested cases: (outer_op, inner_op, a, b, c, ans)."""
    ops = ("add", "sub")
    train, test = [], []
    for i in range(64):
        op1 = ops[i % 2]
        op2 = ops[(i // 2) % 2]
        a = (i * 7 + 1) % 10
        b = (i * 3 + 2) % 10
        c = (i * 9 + 4) % 10
        mid = op_apply(op1, a, b)
        ans = op_apply(op2, mid, c)
        rec = (op2, op1, a, b, c, ans)
        if i % 4 == 3:
            test.append(rec)
        else:
            train.append(rec)
    return train, test


def format_dyck_infix(op2: str, op1: str, a: int, b: int, c: int, ans: int) -> Tuple[bytes, bytes, bytes]:
    s1, s2 = op_infix_sym(op1), op_infix_sym(op2)
    pr = f"({a} {s1} {b}) {s2} {c} = ".encode("ascii")
    ex = str(ans).encode("ascii")
    return pr + ex + b"\n", pr, ex


def format_dyck_call(op2: str, op1: str, a: int, b: int, c: int, ans: int) -> Tuple[bytes, bytes, bytes]:
    pr = f"{op2}({op1}({a},{b}), {c}) -> ".encode("ascii")
    ex = str(ans).encode("ascii")
    return pr + ex + b"\n", pr, ex


def format_dyck_nested_right(op2: str, op1: str, a: int, b: int, c: int) -> Tuple[bytes, bytes]:
    """Precedence / grouping contrast: a op2 (b op1 c) = ans."""
    s1, s2 = op_infix_sym(op1), op_infix_sym(op2)
    ans = op_apply(op2, a, op_apply(op1, b, c))
    return f"{a} {s2} ({b} {s1} {c}) = ".encode("ascii"), str(ans).encode("ascii")


def build_def_and_trace_cases() -> Dict:
    """Build Probe 6 non-abelian `def` decomposition/recomposition and swapped register traces."""
    # Unified order-6 domain: add6, sub6, s3 (non-commuting!)
    ops6 = ("add6", "sub6", "s3")
    op_pairs = [(o1, o2) for o1 in ops6 for o2 in ops6]
    # Hold out 2 (op1, op2) compositions for recomposition test!
    held_op_pairs = {("s3", "sub6"), ("sub6", "s3")}

    def_train_lines: List[bytes] = []
    def_test_unseen_ab: List[Tuple[bytes, bytes]] = []
    def_test_unseen_ops: List[Tuple[bytes, bytes]] = []

    for o1, o2 in op_pairs:
        fname = f"fn_{o1}_{o2}"
        header = f"def {fname}(x,y):\n  return {o2}({o1}(x,y), y)\n".encode("ascii")
        if (o1, o2) not in held_op_pairs:
            def_train_lines.append(header)
        for i in range(18):
            a = (i * 5 + 1) % 6
            b = (i * 3 + 2) % 6
            if a == b:
                b = (b + 1) % 6
            out = op_apply(o2, op_apply(o1, a, b), b)
            pr = f"{fname}({a},{b}) -> ".encode("ascii")
            ex = str(out).encode("ascii")
            if (o1, o2) in held_op_pairs:
                if i < 6:
                    def_test_unseen_ops.append((header + pr, ex))
            elif i < 12:
                def_train_lines.append(header + pr + ex + b"\n\n")
            else:
                def_test_unseen_ab.append((pr, ex))

    # Variable-length swapped-order non-abelian register traces (lengths 2, 3, 4) using S_3 and D_4
    trace_train: List[bytes] = []
    trace_swap_pairs: List[Tuple[bytes, bytes, bytes, bytes, int]] = []  # (pr_fwd, ex_fwd, pr_rev, ex_rev, length)

    # Length-2 swapped pairs over S_3/D_4: OP1 r2 r0 r1; OP2 r3 r2 r1 vs swapped OP2; OP1
    for i in range(32):
        a = (i * 3 + 1) % 6
        b = (i * 5 + 2) % 6
        if a == b:
            b = (b + 1) % 6
        o1, o2 = ("s3", "sub6") if i % 2 == 0 else ("s3", "add6")
        c_fwd = op_apply(o2, op_apply(o1, a, b), b)
        c_rev = op_apply(o1, op_apply(o2, a, b), b)
        r1, r2 = op_reg_sym(o1), op_reg_sym(o2)
        pr_fwd = f"r0={a} r1={b} | {r1} r2 r0 r1; {r2} r3 r2 r1 -> r3=".encode("ascii")
        pr_rev = f"r0={a} r1={b} | {r2} r2 r0 r1; {r1} r3 r2 r1 -> r3=".encode("ascii")
        if i < 20:
            trace_train.append(pr_fwd + str(c_fwd).encode("ascii") + b"\n")
            trace_train.append(pr_rev + str(c_rev).encode("ascii") + b"\n")
        elif c_fwd != c_rev:
            trace_swap_pairs.append((pr_fwd, str(c_fwd).encode("ascii"), pr_rev, str(c_rev).encode("ascii"), 2))

    # Length-3 and length-4 D_4/S_3 traces (non-commuting)
    for i in range(24):
        a = (i * 3 + 1) % 8
        b = (i * 5 + 3) % 8
        if a == b:
            b = (b + 2) % 8
        s1 = op_apply("d4", a, b)
        s2 = op_apply("sub8", s1, b)
        s3 = op_apply("d4", s2, a)
        r1_s2 = op_apply("sub8", a, b)
        r2_s2 = op_apply("d4", r1_s2, b)
        r3_s2 = op_apply("d4", r2_s2, a)
        pr_f = f"r0={a} r1={b} | D4M r2 r0 r1; SUB8 r3 r2 r1; D4M r4 r3 r0 -> r4=".encode("ascii")
        pr_r = f"r0={a} r1={b} | SUB8 r2 r0 r1; D4M r3 r2 r1; D4M r4 r3 r0 -> r4=".encode("ascii")
        if i < 14:
            trace_train.append(pr_f + str(s3).encode("ascii") + b"\n")
            trace_train.append(pr_r + str(r3_s2).encode("ascii") + b"\n")
        elif s3 != r3_s2:
            trace_swap_pairs.append((pr_f, str(s3).encode("ascii"), pr_r, str(r3_s2).encode("ascii"), 3))

        # Length-4 trace
        t4 = op_apply("add8", s3, b)
        rt4 = op_apply("add8", r3_s2, b)
        pr_f4 = f"r0={a} r1={b} | D4M r2 r0 r1; SUB8 r3 r2 r1; D4M r4 r3 r0; ADD8 r5 r4 r1 -> r5=".encode("ascii")
        pr_r4 = f"r0={a} r1={b} | SUB8 r2 r0 r1; D4M r3 r2 r1; D4M r4 r3 r0; ADD8 r5 r4 r1 -> r5=".encode("ascii")
        if i < 14:
            trace_train.append(pr_f4 + str(t4).encode("ascii") + b"\n")
            trace_train.append(pr_r4 + str(rt4).encode("ascii") + b"\n")
        elif t4 != rt4 and i < 20:
            trace_swap_pairs.append((pr_f4, str(t4).encode("ascii"), pr_r4, str(rt4).encode("ascii"), 4))

    return {
        "def_train": b"".join(def_train_lines),
        "def_test_unseen_ab": def_test_unseen_ab,
        "def_test_unseen_ops": def_test_unseen_ops,
        "trace_train": b"".join(trace_train),
        "trace_swap_pairs": trace_swap_pairs,
    }


def build_joint_plain_stream(splits: Dict, dyck_tr: List, code_cases: Dict) -> bytes:
    """Shared deterministic training stream used for S_256 cipher & cut_SR probes."""
    parts: List[bytes] = []
    # Compact core covering c1_infix, c3_call_eq, c4_call_arrow, c5_call_nl, c7_reg, dyck, def, trace.
    sub_items = splits["mod5"][0] + splits["s3"][0][:20] + splits["d4"][0][:24] + splits["mod10"][0][:40]
    for r in range(2):
        ordered = coprime_order(sub_items, 19 + r * 10)
        for idx, (op, a, b) in enumerate(ordered):
            for c in ("c1_infix", "c3_call_eq", "c4_call_arrow", "c5_call_nl", "c7_reg"):
                if (idx + r) % 2 == 0 or c in ("c1_infix", "c3_call_eq"):
                    ln, _, _, _ = format_equation(c, op, a, b)
                    parts.append(ln)
    for op2, op1, a, b, c, ans in dyck_tr:
        parts.append(format_dyck_infix(op2, op1, a, b, c, ans)[0])
        parts.append(format_dyck_call(op2, op1, a, b, c, ans)[0])
    parts.append(code_cases["def_train"])
    parts.append(code_cases["trace_train"])
    return b"".join(parts)


# ---------------------------------------------------------------------------
# Probe runners
# ---------------------------------------------------------------------------

def _train_temp(cli: AthenaCLI, root: str, name: str, data: bytes) -> Tuple[str, str, Dict]:
    sdir = os.path.join(root, name)
    data_path = os.path.join(root, f"{name}.txt")
    with open(data_path, "wb") as f:
        f.write(data)
    cli.new(sdir)
    cli.hear(sdir, [data_path])
    st = cli.status(sdir)
    return sdir, data_path, st


def _mean(xs: Sequence[float]) -> float:
    return sum(xs) / len(xs) if xs else 0.0


def eval_codec_queries(
    cli: AthenaCLI,
    sdir: str,
    codec: str,
    queries: Sequence[Tuple[str, int, int]],
    sigma: Optional[bytes] = None,
) -> Dict:
    prompts: List[bytes] = []
    expected: List[bytes] = []
    for op, a, b in queries:
        _, pr_open, exp, _ = format_equation(codec, op, a, b)
        if sigma is not None:
            prompts.append(apply_cipher(pr_open, sigma))
            expected.append(apply_cipher(exp, sigma))
        else:
            prompts.append(pr_open)
            expected.append(exp)
    replies = cli.say_batch(sdir, prompts)
    nl_b = apply_cipher(b"\n", sigma) if sigma is not None else b"\n"
    sp_b = apply_cipher(b" ", sigma) if sigma is not None else b" "
    bounds = (nl_b, sp_b)
    ok = 0
    for rep, exp in zip(replies, expected):
        hit, _ = score_open_answer(rep, exp, bounds)
        ok += int(hit)
    return {
        "n": len(queries),
        "hits": ok,
        "acc": ok / max(1, len(queries)),
        "samples": [
            {
                "prompt": prompts[i].decode("latin1"),
                "expected": expected[i].decode("latin1"),
                "reply": replies[i][:24].decode("latin1"),
            }
            for i in range(min(3, len(queries)))
        ],
    }


def eval_slot_binding(cli: AthenaCLI, sdir: str, codec: str, queries: Sequence[Tuple[str, int, int]]) -> Dict:
    """Measure exact accuracy on asymmetric non-commuting pairs (a, b) where op(a,b) != op(b,a)."""
    asym: List[Tuple[str, int, int]] = []
    for op, a, b in queries:
        if op not in ("sub5", "sub", "s3", "d4"):
            continue
        if a != b and op_apply(op, a, b) != op_apply(op, b, a):
            asym.append((op, a, b))
    if not asym:
        return {"n": 0, "hits": 0, "acc": 0.0}
    prompts, expected = [], []
    for op, a, b in asym:
        _, pr1, ex1, _ = format_equation(codec, op, a, b)
        _, pr2, ex2, _ = format_equation(codec, op, b, a)
        prompts.extend((pr1, pr2))
        expected.extend((ex1, ex2))
    replies = cli.say_batch(sdir, prompts)
    pair_ok = 0
    single_ok = 0
    for i in range(0, len(prompts), 2):
        h1, _ = score_open_answer(replies[i], expected[i], (b"\n", b" "))
        h2, _ = score_open_answer(replies[i + 1], expected[i + 1], (b"\n", b" "))
        single_ok += int(h1) + int(h2)
        pair_ok += int(h1 and h2)
    return {
        "n_pairs": len(asym),
        "pair_hits": pair_ok,
        "pair_acc": pair_ok / len(asym),
        "single_acc": single_ok / (2 * len(asym)),
    }


def verify_split_disjoint(splits: Dict[str, Tuple[List[Tuple[str, int, int]], List[Tuple[str, int, int]]]]) -> Dict[str, int]:
    """Assert zero train/test tuple overlap across all splits (including c2_spaced 50q = mod5 + mod10)."""
    overlaps: Dict[str, int] = {}
    for name, (tr, te) in splits.items():
        ov = len(set(tr) & set(te))
        overlaps[name] = ov
        if ov:
            raise AssertionError(f"train/test leak detected in split {name!r}: {ov} overlapping tuples")
    c2_n = len(splits["mod5"][1]) + len(splits["mod10"][1])
    if c2_n != 50:
        raise AssertionError(f"expected exactly 50 c2_spaced test queries (mod5+mod10), got {c2_n}")
    return overlaps


def count_c2_spaced_leaks(stream: bytes, splits: Dict) -> int:
    """Count verbatim held-out c2_spaced (mod5 + mod10, 50q) lines present in `stream`."""
    test_lines = {
        format_equation("c2_spaced", op, a, b)[0].rstrip(b"\n")
        for op, a, b in (splits["mod5"][1] + splits["mod10"][1])
    }
    stream_lines = set(stream.split(b"\n"))
    return len(test_lines & stream_lines)


def run_panel(cli: AthenaCLI, base_filter: Optional[int] = None) -> Dict:
    t0 = time.monotonic()
    splits = build_table_splits()
    split_overlaps = verify_split_disjoint(splits)
    dyck_tr, dyck_te = build_dyck_cases()
    code_cases = build_def_and_trace_cases()
    joint_plain = build_joint_plain_stream(splits, dyck_tr, code_cases)

    # Build deterministic true S_256 derangements over the exact corpus alphabet.
    sigma1 = make_sigma1_printable(joint_plain)
    sigma2 = make_sigma2_raw(joint_plain)

    all_test_q = splits["mod5"][1] + splits["mod10"][1] + splits["s3"][1] + splits["d4"][1]
    carry_test_q = splits["carry"][1]
    slot_test_q = splits["mod5"][1] + splits["mod10"][1] + splits["s3"][1] + splits["d4"][1]

    with tempfile.TemporaryDirectory(prefix="athena_codec_panel_") as root:
        # ------------------------------------------------------------------
        # Probe 1: 7-Codec Equivalence Matrix
        # ------------------------------------------------------------------
        probe1: Dict = {"codecs": {}, "split_overlaps": split_overlaps}
        state_ratios: List[float] = []
        ood_carry_accs: List[float] = []
        slot_accs: List[float] = []
        shape_ids: Dict[str, Optional[str]] = {}
        c1_dir = ""
        c3_dir = ""

        for codec in CODEC_NAMES:
            data = render_codec_corpus(codec, splits, repeats=2)
            sdir, _, st = _train_temp(cli, root, f"p1_{codec}", data)
            if codec == "c1_infix":
                c1_dir = sdir
            elif codec == "c3_call_eq":
                c3_dir = sdir
            res_mod5 = eval_codec_queries(cli, sdir, codec, splits["mod5"][1])
            res_mod10 = eval_codec_queries(cli, sdir, codec, splits["mod10"][1])
            res_s3 = eval_codec_queries(cli, sdir, codec, splits["s3"][1])
            res_d4 = eval_codec_queries(cli, sdir, codec, splits["d4"][1])
            res_carry = eval_codec_queries(cli, sdir, codec, carry_test_q)
            res_slot = eval_slot_binding(cli, sdir, codec, slot_test_q)
            all_hits = res_mod5["hits"] + res_mod10["hits"] + res_s3["hits"] + res_d4["hits"]
            all_n = res_mod5["n"] + res_mod10["n"] + res_s3["n"] + res_d4["n"]
            s_ratio = st["state_bytes"] / max(1, len(data))
            state_ratios.append(s_ratio)
            ood_carry_accs.append(res_carry["acc"])
            slot_accs.append(res_slot["pair_acc"])
            shape_ids[codec] = st["shape_id"]
            probe1["codecs"][codec] = {
                "corpus_bytes": len(data),
                "state_bytes": st["state_bytes"],
                "state_bytes_ratio": round(s_ratio, 6),
                "acc_overall": round(all_hits / max(1, all_n), 6),
                "acc_mod5": round(res_mod5["acc"], 6),
                "acc_mod10": round(res_mod10["acc"], 6),
                "acc_s3": round(res_s3["acc"], 6),
                "acc_d4": round(res_d4["acc"], 6),
                "acc_ood_carry": round(res_carry["acc"], 6),
                "slot_binding_pair_acc": round(res_slot["pair_acc"], 6),
                "samples": res_mod10["samples"],
                "telemetry": {
                    "lv0_vertices": st["lv0_vertices"],
                    "lv0_ports": st["lv0_ports"],
                    "pixel_ports": st["pixel_ports"],
                    "cosets": st["cosets"],
                    "joint_laws_alu": st["joint_laws_alu"],
                    "joint_laws_perm": st["joint_laws_perm"],
                    "binder_settled": st["binder_settled"],
                    "shape_line_present": st["shape_line_present"],
                    "shape_id": st["shape_id"],
                    "shape_fields": st["shape_fields"],
                },
            }

        probe1["mean_acc_overall"] = round(_mean([v["acc_overall"] for v in probe1["codecs"].values()]), 6)
        probe1["mean_ood_carry_acc"] = round(_mean(ood_carry_accs), 6)
        probe1["mean_slot_binding_acc"] = round(_mean(slot_accs), 6)

        # ------------------------------------------------------------------
        # Probe 2: Bijective S_256 Byte-Cipher Probe
        # ------------------------------------------------------------------
        cipher_eval_queries = (
            splits["mod5"][1] + splits["s3"][1][:6] + splits["d4"][1][:6] + splits["mod10"][1][:10]
        )
        cipher_eval_codecs = ("c1_infix", "c3_call_eq", "c4_call_arrow", "c5_call_nl", "c7_reg")

        def eval_joint_model(sdir: str, sigma: Optional[bytes]) -> Dict:
            tot_hits = 0
            tot_n = 0
            per_codec = {}
            for cd in cipher_eval_codecs:
                r = eval_codec_queries(cli, sdir, cd, cipher_eval_queries, sigma=sigma)
                per_codec[cd] = round(r["acc"], 6)
                tot_hits += r["hits"]
                tot_n += r["n"]
            # Also evaluate def calls & cut_SR inside cipher probe
            def_prompts = [apply_cipher(pr, sigma) if sigma else pr for pr, _ in code_cases["def_test_unseen_ab"][:8]]
            def_exps = [apply_cipher(ex, sigma) if sigma else ex for _, ex in code_cases["def_test_unseen_ab"][:8]]
            def_reps = cli.say_batch(sdir, def_prompts)
            nl_b = apply_cipher(b"\n", sigma) if sigma else b"\n"
            sp_b = apply_cipher(b" ", sigma) if sigma else b" "
            def_hits = sum(int(score_open_answer(rp, ex, (nl_b, sp_b))[0]) for rp, ex in zip(def_reps, def_exps))
            tot_hits += def_hits
            tot_n += len(def_exps)
            return {
                "hits": tot_hits,
                "n": tot_n,
                "acc": tot_hits / max(1, tot_n),
                "per_codec": per_codec,
                "def_acc": def_hits / max(1, len(def_exps)),
            }

        j_id_dir, _, j_id_st = _train_temp(cli, root, "p2_id", joint_plain)
        j_s1_data = apply_cipher(joint_plain, sigma1)
        j_s1_dir, _, j_s1_st = _train_temp(cli, root, "p2_sigma1", j_s1_data)
        j_s2_data = apply_cipher(joint_plain, sigma2)
        j_s2_dir, _, j_s2_st = _train_temp(cli, root, "p2_sigma2", j_s2_data)

        ev_id = eval_joint_model(j_id_dir, None)
        ev_s1 = eval_joint_model(j_s1_dir, sigma1)
        ev_s2 = eval_joint_model(j_s2_dir, sigma2)

        shape_ids["joint_id"] = j_id_st["shape_id"]
        shape_ids["joint_sigma1"] = j_s1_st["shape_id"]
        shape_ids["joint_sigma2"] = j_s2_st["shape_id"]

        denom = max(EPS, ev_id["acc"])
        ratio_s1 = 0.0 if ev_id["acc"] == 0.0 else (ev_s1["acc"] / denom)
        ratio_s2 = 0.0 if ev_id["acc"] == 0.0 else (ev_s2["acc"] / denom)
        probe2 = {
            "corpus_bytes": len(joint_plain),
            "sigma1_sha256": hashlib.sha256(sigma1).hexdigest()[:16],
            "sigma2_sha256": hashlib.sha256(sigma2).hexdigest()[:16],
            "acc_id": round(ev_id["acc"], 6),
            "acc_sigma1_printable": round(ev_s1["acc"], 6),
            "acc_sigma2_raw_high": round(ev_s2["acc"], 6),
            "cipher_invariance_ratio_sigma1": round(ratio_s1, 6),
            "cipher_invariance_ratio_sigma2": round(ratio_s2, 6),
            "cipher_invariance_ratio_mean": round(0.5 * (ratio_s1 + ratio_s2), 6),
            "id_detail": ev_id,
            "sigma1_detail": ev_s1,
            "sigma2_detail": ev_s2,
            "telemetry_codec_routing": {
                "id": {"sym": j_id_st["codec_sym_bytes"], "sen": j_id_st["codec_sen_bytes"], "bin": j_id_st["codec_bin_bytes"], "state_bytes": j_id_st["state_bytes"]},
                "sigma1": {"sym": j_s1_st["codec_sym_bytes"], "sen": j_s1_st["codec_sen_bytes"], "bin": j_s1_st["codec_bin_bytes"], "state_bytes": j_s1_st["state_bytes"]},
                "sigma2": {"sym": j_s2_st["codec_sym_bytes"], "sen": j_s2_st["codec_sen_bytes"], "bin": j_s2_st["codec_bin_bytes"], "state_bytes": j_s2_st["state_bytes"]},
            },
        }

        # ------------------------------------------------------------------
        # Probe 3: Zero-Shot k-Anchor Cross-Codec Transfer (k in {2, 4, 8})
        # ------------------------------------------------------------------
        base_transfer_data = render_codec_corpus("c1_infix", splits, repeats=2) + render_codec_corpus("c3_call_eq", splits, repeats=1)
        base_tr_dir, _, base_tr_st = _train_temp(cli, root, "p3_base", base_transfer_data)
        anchor_pool = [q for q in splits["mod10"][0] if q[0] == "add"][:16] + [q for q in splits["mod10"][0] if q[0] == "sub"][:16]
        anchor_pool = coprime_order(anchor_pool, 7)
        target_specs = [
            ("c4_call_arrow", None),
            ("c5_call_nl", None),
            ("c6_postfix", None),
            ("cipher_s1_c1", sigma1),
        ]
        probe3: Dict = {"k_values": [2, 4, 8], "targets": {}}
        by_k: Dict[int, List[float]] = {2: [], 4: [], 8: []}
        for tname, t_sig in target_specs:
            t_codec = "c1_infix" if tname == "cipher_s1_c1" else tname
            probe3["targets"][tname] = {}
            for k in (2, 4, 8):
                anchors = anchor_pool[:k]
                anchor_set = set(anchors)
                test_q = [q for q in splits["mod10"][1] if q not in anchor_set]
                anc_bytes = b"".join(format_equation(t_codec, op, a, b)[0] for op, a, b in anchors)
                if t_sig is not None:
                    anc_bytes = apply_cipher(anc_bytes, t_sig)
                kdir = os.path.join(root, f"p3_{tname}_k{k}")
                shutil.copytree(base_tr_dir, kdir)
                anc_file = os.path.join(root, f"p3_{tname}_k{k}.txt")
                with open(anc_file, "wb") as f:
                    f.write(anc_bytes)
                cli.hear(kdir, [anc_file])
                ev = eval_codec_queries(cli, kdir, t_codec, test_q, sigma=t_sig)
                by_k[k].append(ev["acc"])
                probe3["targets"][tname][f"k{k}"] = round(ev["acc"], 6)
        probe3["mean_by_k"] = {f"k{k}": round(_mean(by_k[k]), 6) for k in (2, 4, 8)}

        # ------------------------------------------------------------------
        # Probe 4: Stimulus-vs-Response Cut Probe (cut_SR)
        # ------------------------------------------------------------------
        cut_test_q = [q for q in splits["mod10"][1][:12]] + [q for q in splits["mod5"][1][:4]]
        cut_specs = [
            (j_id_dir, "c1_infix", None, "c1_plain"),
            (j_id_dir, "c4_call_arrow", None, "c4_plain"),
            (j_id_dir, "c5_call_nl", None, "c5_plain"),
            (j_s1_dir, "c1_infix", sigma1, "c1_sigma1"),
            (j_s1_dir, "c4_call_arrow", sigma1, "c4_sigma1"),
        ]
        open_ok = 0
        open_echo = 0
        open_tot = 0
        pre_ok = 0
        pre_tot = 0
        cut_detail: Dict = {}
        for sdir, cd, sig, tag in cut_specs:
            p_open, p_pre, ex_open, ex_pre_opts, pre_raws = [], [], [], [], []
            for op, a, b in cut_test_q:
                _, pr_o, exp_o, pre_opts = format_equation(cd, op, a, b)
                if cd == "c1_infix":
                    pr_p = f"{a}{op_infix_sym(op)}{b}".encode("ascii")
                else:
                    pr_p = f"{op}({a},{b})".encode("ascii")
                if sig is not None:
                    p_open.append(apply_cipher(pr_o, sig))
                    p_pre.append(apply_cipher(pr_p, sig))
                    ex_open.append(apply_cipher(exp_o, sig))
                    ex_pre_opts.append(tuple(apply_cipher(x, sig) for x in pre_opts))
                    pre_raws.append(apply_cipher(pr_p, sig))
                else:
                    p_open.append(pr_o)
                    p_pre.append(pr_p)
                    ex_open.append(exp_o)
                    ex_pre_opts.append(pre_opts)
                    pre_raws.append(pr_p)
            reps = cli.say_batch(sdir, p_open + p_pre)
            ro, rp = reps[: len(p_open)], reps[len(p_open) :]
            nl_b = apply_cipher(b"\n", sig) if sig is not None else b"\n"
            sp_b = apply_cipher(b" ", sig) if sig is not None else b" "
            c_oo = c_oe = c_po = 0
            for rep, exp, pr_p in zip(ro, ex_open, pre_raws):
                hit, _ = score_open_answer(rep, exp, (nl_b, sp_b))
                c_oo += int(hit)
                if not hit and is_echo(rep, pr_p, exp, sigma=sig):
                    c_oe += 1
            for rep, opts in zip(rp, ex_pre_opts):
                # Accept trigger+answer or full echo+trigger+answer, stopping at newline/double-newline.
                line = rep.split(nl_b, 1)[0]
                matched = False
                for opt in opts:
                    if nl_b in opt:
                        if rep.startswith(opt):
                            matched = True
                            break
                    elif line == opt or rep.startswith(opt + nl_b) or rep.startswith(opt + sp_b):
                        matched = True
                        break
                c_po += int(matched)
            open_ok += c_oo
            open_echo += c_oe
            open_tot += len(p_open)
            pre_ok += c_po
            pre_tot += len(p_pre)
            cut_detail[tag] = {
                "open_acc": round(c_oo / max(1, len(p_open)), 6),
                "open_echo_rate": round(c_oe / max(1, len(p_open)), 6),
                "pre_trigger_acc": round(c_po / max(1, len(p_pre)), 6),
            }
        echo_vs_answer_err = ((open_tot - open_ok) + (pre_tot - pre_ok)) / max(1, open_tot + pre_tot)
        probe4 = {
            "open_exact_acc": round(open_ok / max(1, open_tot), 6),
            "open_echo_rate": round(open_echo / max(1, open_tot), 6),
            "pre_trigger_acc": round(pre_ok / max(1, pre_tot), 6),
            "echo_vs_answer_err": round(echo_vs_answer_err, 6),
            "detail": cut_detail,
        }

        # ------------------------------------------------------------------
        # Probe 5: Multi-Op & Dyck Nesting Probe
        # ------------------------------------------------------------------
        dyck_stream = b"".join(
            format_dyck_infix(op2, op1, a, b, c, ans)[0] + format_dyck_call(op2, op1, a, b, c, ans)[0]
            for op2, op1, a, b, c, ans in (dyck_tr + dyck_tr)
        )
        # Reuse j_id_dir augmented? Better: clean small dedicated model so Dyck signal is sharp.
        d_dir, _, _ = _train_temp(cli, root, "p5_dyck", dyck_stream)
        d_pr_in, d_ex_in, d_pr_cl, d_ex_cl, d_pr_rg, d_ex_rg = [], [], [], [], [], []
        for op2, op1, a, b, c, ans in dyck_te:
            _, pi, ei = format_dyck_infix(op2, op1, a, b, c, ans)
            _, pc, ec = format_dyck_call(op2, op1, a, b, c, ans)
            pr_r, ex_r = format_dyck_nested_right(op2, op1, a, b, c)
            d_pr_in.append(pi)
            d_ex_in.append(ei)
            d_pr_cl.append(pc)
            d_ex_cl.append(ec)
            d_pr_rg.append(pr_r)
            d_ex_rg.append(ex_r)
        d_reps = cli.say_batch(d_dir, d_pr_in + d_pr_cl + d_pr_rg)
        n_d = len(dyck_te)
        h_in = sum(int(score_open_answer(r, e, (b"\n", b" "))[0]) for r, e in zip(d_reps[:n_d], d_ex_in))
        h_cl = sum(int(score_open_answer(r, e, (b"\n", b" "))[0]) for r, e in zip(d_reps[n_d : 2 * n_d], d_ex_cl))
        h_rg = sum(int(score_open_answer(r, e, (b"\n", b" "))[0]) for r, e in zip(d_reps[2 * n_d :], d_ex_rg))
        dyck_comp_acc = (h_in + h_cl + h_rg) / max(1, 3 * n_d)
        probe5 = {
            "n_tuples": n_d,
            "infix_left_acc": round(h_in / max(1, n_d), 6),
            "call_nested_acc": round(h_cl / max(1, n_d), 6),
            "right_grouped_ood_acc": round(h_rg / max(1, n_d), 6),
            "dyck_comp_acc": round(dyck_comp_acc, 6),
        }

        # ------------------------------------------------------------------
        # Probe 6: Non-Abelian Code Decomposition & Recomposition Probe
        # ------------------------------------------------------------------
        # Eval def_ab, def_ops, and swapped-order traces on j_id_dir (already trained on def_train + trace_train)
        # AND def_ab under sigma_1 on j_s1_dir!
        p6_prompts_plain = (
            [p for p, _ in code_cases["def_test_unseen_ab"]]
            + [p for p, _ in code_cases["def_test_unseen_ops"]]
        )
        p6_exps_plain = (
            [e for _, e in code_cases["def_test_unseen_ab"]]
            + [e for _, e in code_cases["def_test_unseen_ops"]]
        )
        p6_reps_plain = cli.say_batch(j_id_dir, p6_prompts_plain)
        n_ab = len(code_cases["def_test_unseen_ab"])
        h_def_ab = sum(int(score_open_answer(r, e, (b"\n", b" "))[0]) for r, e in zip(p6_reps_plain[:n_ab], p6_exps_plain[:n_ab]))
        h_def_ops = sum(int(score_open_answer(r, e, (b"\n", b" "))[0]) for r, e in zip(p6_reps_plain[n_ab:], p6_exps_plain[n_ab:]))

        # Ciphered def keywords probe
        def_s1_pr = [apply_cipher(p, sigma1) for p, _ in code_cases["def_test_unseen_ab"]]
        def_s1_ex = [apply_cipher(e, sigma1) for _, e in code_cases["def_test_unseen_ab"]]
        def_s1_rp = cli.say_batch(j_s1_dir, def_s1_pr)
        nl_s1, sp_s1 = apply_cipher(b"\n", sigma1), apply_cipher(b" ", sigma1)
        h_def_s1 = sum(int(score_open_answer(r, e, (nl_s1, sp_s1))[0]) for r, e in zip(def_s1_rp, def_s1_ex))

        # Swapped-order non-abelian register traces (lengths 2, 3, 4)
        swaps = code_cases["trace_swap_pairs"]
        tr_prompts = []
        for pf, _, pr, _, _ in swaps:
            tr_prompts.extend((pf, pr))
        tr_reps = cli.say_batch(j_id_dir, tr_prompts)
        swap_pair_hits = 0
        swap_single_hits = 0
        swap_confused = 0
        by_len: Dict[int, List[int]] = {}
        for idx, (_, ef, _, er, ln) in enumerate(swaps):
            rf = tr_reps[2 * idx]
            rr = tr_reps[2 * idx + 1]
            hf, gf = score_open_answer(rf, ef, (b"\n", b" "))
            hr, gr = score_open_answer(rr, er, (b"\n", b" "))
            swap_single_hits += int(hf) + int(hr)
            swap_pair_hits += int(hf and hr)
            if gf == er:
                swap_confused += 1
            if gr == ef:
                swap_confused += 1
            by_len.setdefault(ln, []).append(int(hf and hr))
        non_comm_acc = swap_pair_hits / max(1, len(swaps))
        probe6 = {
            "def_unseen_ab_acc": round(h_def_ab / max(1, n_ab), 6),
            "def_unseen_ops_acc": round(h_def_ops / max(1, len(code_cases["def_test_unseen_ops"])), 6),
            "def_cipher_sigma1_acc": round(h_def_s1 / max(1, n_ab), 6),
            "trace_swap_pairs": len(swaps),
            "trace_swap_single_acc": round(swap_single_hits / max(1, 2 * len(swaps)), 6),
            "trace_swap_confusion_rate": round(swap_confused / max(1, 2 * len(swaps)), 6),
            "non_commutativity_acc": round(non_comm_acc, 6),
            "trace_swap_by_len": {f"len{k}": round(_mean(v), 6) for k, v in sorted(by_len.items())},
        }

    # Shape ID match: prefer direct multi-codec `id_match_pm` from `shape:` telemetry
    multi_match_pms: List[float] = []
    for st_cand in (j_id_st, base_tr_st):
        if st_cand.get("shape_line_present") and "id_match_pm" in st_cand.get("shape_fields", {}):
            try:
                multi_match_pms.append(int(st_cand["shape_fields"]["id_match_pm"]) / 1000.0)
            except ValueError:
                pass
    present_shapes = {k: v for k, v in shape_ids.items() if v is not None}
    ref_shape = shape_ids.get("c1_infix")
    if multi_match_pms:
        shape_id_match: Optional[float] = round(_mean(multi_match_pms), 6)
        shape_status = f"present(j_id={j_id_st['shape_raw']} | p3={base_tr_st['shape_raw']})"
    elif ref_shape is not None and present_shapes:
        shape_id_match = round(
            sum(1 for v in present_shapes.values() if v == ref_shape) / len(present_shapes), 6
        )
        shape_status = "present"
    else:
        shape_id_match = None
        shape_status = "absent_in_status"

    ood_carry_and_comp = round(0.5 * (probe1["mean_ood_carry_acc"] + probe5["dyck_comp_acc"]), 6)
    elapsed_s = round(time.monotonic() - t0, 3)

    metrics = {
        "shape_id_match": shape_id_match,
        "cipher_invariance_ratio": probe2["cipher_invariance_ratio_mean"],
        "zero_shot_transfer_k2": probe3["mean_by_k"]["k2"],
        "zero_shot_transfer_k4": probe3["mean_by_k"]["k4"],
        "zero_shot_transfer_k8": probe3["mean_by_k"]["k8"],
        "ood_carry_and_comp_acc": ood_carry_and_comp,
        "echo_vs_answer_err": probe4["echo_vs_answer_err"],
        "non_commutativity_acc": probe6["non_commutativity_acc"],
        "state_bytes_ratio": round(_mean(state_ratios), 6),
        "res_slot_binding_acc": probe1["mean_slot_binding_acc"],
    }

    return {
        "panel": "codec_bridge_panel",
        "version": "v4.b2",
        "binary": cli.binary,
        "card_mode": "card" if cli.use_card else "card=here",
        "beam": cli.beam,
        "elapsed_s": elapsed_s,
        "shape_status": shape_status,
        "shape_ids": shape_ids,
        "metrics": metrics,
        "probes": {
            "1_codec_matrix": probe1,
            "2_byte_cipher": probe2,
            "3_cross_codec_transfer": probe3,
            "4_cut_sr": probe4,
            "5_dyck_multi_op": probe5,
            "6_code_non_abelian": probe6,
        },
    }


def print_summary(report: Dict) -> None:
    m = report["metrics"]
    print(f"=== codec_bridge_panel ({report['card_mode']}, {report['elapsed_s']:.2f}s) ===")
    print(f"  shape_id_match           : {m['shape_id_match']} ({report['shape_status']})")
    print(f"  cipher_invariance_ratio  : {m['cipher_invariance_ratio']:.4f}"
          f"  (id={report['probes']['2_byte_cipher']['acc_id']:.4f},"
          f" s1={report['probes']['2_byte_cipher']['acc_sigma1_printable']:.4f},"
          f" s2={report['probes']['2_byte_cipher']['acc_sigma2_raw_high']:.4f})")
    print(f"  zero_shot_transfer k2/4/8: {m['zero_shot_transfer_k2']:.4f} / {m['zero_shot_transfer_k4']:.4f} / {m['zero_shot_transfer_k8']:.4f}")
    print(f"  ood_carry_and_comp_acc   : {m['ood_carry_and_comp_acc']:.4f}"
          f"  (carry={report['probes']['1_codec_matrix']['mean_ood_carry_acc']:.4f},"
          f" dyck={report['probes']['5_dyck_multi_op']['dyck_comp_acc']:.4f})")
    print(f"  echo_vs_answer_err       : {m['echo_vs_answer_err']:.4f}"
          f"  (open_acc={report['probes']['4_cut_sr']['open_exact_acc']:.4f},"
          f" open_echo={report['probes']['4_cut_sr']['open_echo_rate']:.4f},"
          f" pre_acc={report['probes']['4_cut_sr']['pre_trigger_acc']:.4f})")
    print(f"  non_commutativity_acc    : {m['non_commutativity_acc']:.4f}"
          f"  (def_ab={report['probes']['6_code_non_abelian']['def_unseen_ab_acc']:.4f},"
          f" def_ops={report['probes']['6_code_non_abelian']['def_unseen_ops_acc']:.4f})")
    print(f"  state_bytes_ratio        : {m['state_bytes_ratio']:.4f}")
    print(f"  res_slot_binding_acc     : {m['res_slot_binding_acc']:.4f}")
    print("  -- 7-codec matrix --")
    for cd, d in report["probes"]["1_codec_matrix"]["codecs"].items():
        print(f"    {cd:14s}: acc={d['acc_overall']:.4f} mod5={d['acc_mod5']:.3f} mod10={d['acc_mod10']:.3f}"
              f" s3={d['acc_s3']:.3f} d4={d['acc_d4']:.3f} carry={d['acc_ood_carry']:.3f}"
              f" slot={d['slot_binding_pair_acc']:.3f} state/data={d['state_bytes_ratio']:.2f}")


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Deterministic 6-probe codec-invariant functional shape panel.")
    ap.add_argument("--bin", default="build/athena", help="Path to athena binary")
    ap.add_argument("--card", action="store_true", help="Run on GPU card instead of card=here")
    ap.add_argument("--beam", type=int, default=0, help="Beam width for athena say (0 = greedy)")
    ap.add_argument("--timeout", type=int, default=120, help="Per-CLI timeout in seconds")
    ap.add_argument("--out", default=None, help="Optional JSON output path")
    args = ap.parse_args(argv)

    if not os.path.isfile(args.bin):
        print(f"error: binary not found: {args.bin}", file=sys.stderr)
        return 1

    cli = AthenaCLI(args.bin, use_card=args.card, beam=args.beam, timeout=args.timeout)
    report = run_panel(cli)
    print_summary(report)
    if args.out:
        out_dir = os.path.dirname(os.path.abspath(args.out))
        if out_dir:
            os.makedirs(out_dir, exist_ok=True)
        with open(args.out, "w", encoding="utf-8") as f:
            json.dump(report, f, indent=2)
            f.write("\n")
        print(f"  wrote JSON: {args.out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
