#!/usr/bin/env python3
"""Deterministic zero-private-data small-sample grokking & information-economy lab (8 KiB -> 16 MiB).

Pure Python 3 stdlib only. Zero PRNG / random seeds. Builds a deterministic mixed
multi-domain stream at each target size N in {8K, 32K, 128K, 512K, 2M, 8M, 16M}:
  - 25% Track (a): 7-codec arithmetic-to-code (unambiguous infix ops) + S_256 cipher + cut_SR
                   + Dyck nesting + non-abelian def/register traces
  - 20% Track (b): Chiral 3-cycles (A->B->C->A) + role-swap persistence probes at t in {1,3,7,15,31,63}
  - 40% Track (c): Self-contained synthetic prose + C23/Python snippets + tiny stripped ELF bytes
  - 15% Track (d): Compact 2x repeated 8x8 sensory waves/glyphs framed symmetrically for PortCodec +
                   Rings + Membrane episodes paired with symbolic class labels, plus shuffled-label foil.

Evaluates each rung through `build/athena` (`new`, `hear`, `status`, `geom`, `say`, `say beam=4`),
auto-detects supported runtime causal ablation flags (`no-lv2`, `no-scope`, `no-slots`, `no-shape`,
`no-coset`, `no-basin`, and forward-compatible `no-phase`, `no-turn-damp`, `no-smith-j`),
parses all v4.C + forward-compatible v4.D status/geom observables, and tracks all 9 falsifiable
grokking phase-transition gates across N with optional JSON (`--out`) and Markdown (`--md`) export.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Callable, Dict, List, Optional, Sequence, Tuple


def _load_panel():
    here = os.path.dirname(os.path.abspath(__file__))
    path = os.path.join(here, "codec_bridge_panel.py")
    spec = importlib.util.spec_from_file_location("codec_bridge_panel", path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load {path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


CBP = _load_panel()

EXPECTED_INFIX_OPS: Dict[str, str] = {
    "add5": "^",
    "sub5": "~",
    "add": "&",
    "sub": "!",
    "add_raw": "+",
    "s3": "#",
    "d4": "@",
}
for _op, _sym in EXPECTED_INFIX_OPS.items():
    if CBP.op_infix_sym(_op) != _sym:
        raise RuntimeError(f"infix op mismatch for {_op}: got {CBP.op_infix_sym(_op)!r}, expected {_sym!r}")

DEFAULT_SIZES = "8K,32K,128K,512K,2M,8M,16M"
PERSIST_LAGS: Tuple[int, ...] = (1, 3, 7, 15, 31, 63, 255)
CANDIDATE_ABLATIONS: Tuple[str, ...] = (
    "no-lv2",
    "no-scope",
    "no-slots",
    "no-shape",
    "no-coset",
    "no-basin",
    "no-phase",
    "no-turn-damp",
    "no-smith-j",
)

# ---------------------------------------------------------------------------
# Track (b): Chiral 3-cycles & role-swap persistence (disjoint filler vocab)
# ---------------------------------------------------------------------------

ENTITIES_A = ("Mara", "Toma", "Kira", "Daro", "Sela", "Bram")
ENTITIES_B = ("Veda", "Orin", "Nila", "Jora", "Lina", "Perr")
ENTITIES_C = ("Hana", "Reno", "Zara", "Milo", "Tova", "Cori")
CYCLE_VERBS = ("follows", "guards", "signals")
ROLE_OBJECTS = ("key", "map", "bell", "coin", "book", "lamp")
NEUTRAL_FILLERS = (
    "The wind turns east across the ridge.",
    "Cold mist settles along the dry stone wall.",
    "A distant gull circles above the gray harbor.",
    "Slow clouds drift north beyond the pine valley.",
    "Pale sunlight warms the quiet cedar dock.",
    "Thin rain taps steadily on the slate roof.",
    "Low tide exposes smooth pebbles near the pier.",
    "Dry leaves gather neatly beside the iron gate.",
)


def chiral_cycle_block(idx: int) -> bytes:
    """Emit forward or reversed chiral 3-cycle with explicit next-link query."""
    a = ENTITIES_A[idx % len(ENTITIES_A)]
    b = ENTITIES_B[(idx * 5) % len(ENTITIES_B)]
    c = ENTITIES_C[(idx * 7) % len(ENTITIES_C)]
    v1, v2, v3 = CYCLE_VERBS
    if idx % 2 == 0:
        return f"{a} {v1} {b}. {b} {v2} {c}. {c} {v3} {a}. next_after({c})={a}\n".encode("ascii")
    return f"{a} {v1} {c}. {c} {v2} {b}. {b} {v3} {a}. next_after({b})={a}\n".encode("ascii")


def role_swap_block(idx: int, lag: int) -> bytes:
    """Emit role-swap sentence + `lag` neutral filler clauses + recipient query."""
    g = ENTITIES_A[idx % len(ENTITIES_A)]
    r = ENTITIES_B[(idx * 3 + 1) % len(ENTITIES_B)]
    obj = ROLE_OBJECTS[(idx * 5) % len(ROLE_OBJECTS)]
    if (idx // 2) % 2 == 1:
        g, r = r, g
    filler = " ".join(NEUTRAL_FILLERS[(idx + j) % len(NEUTRAL_FILLERS)] for j in range(lag))
    return f"{g} gave the {obj} to {r}. {filler} holder({obj})={r}\n".encode("ascii")


def build_track_b_bytes(target: int) -> bytes:
    """Emit whole chiral/role-swap lines up to `target` bytes (never tearing a line)."""
    out = bytearray()
    idx = 0
    while True:
        blk_c = chiral_cycle_block(idx)
        if len(out) + len(blk_c) > target:
            break
        out.extend(blk_c)
        lag = PERSIST_LAGS[idx % len(PERSIST_LAGS)]
        if target < 24576 and lag > 15:
            lag = PERSIST_LAGS[idx % 4]
        blk_r = role_swap_block(idx, lag)
        if len(out) + len(blk_r) <= target:
            out.extend(blk_r)
        idx += 1
    return bytes(out)


def build_track_b_eval() -> Tuple[List[Tuple[bytes, bytes, bool]], Dict[int, List[Tuple[bytes, bytes]]]]:
    """Return chiral 3-cycle test pairs (prompt, expected, cw) and role-swap tests keyed by lag."""
    chiral_tests: List[Tuple[bytes, bytes, bool]] = []
    for k in range(12):
        i = 100 + k
        a = ENTITIES_A[i % len(ENTITIES_A)]
        b = ENTITIES_B[(i * 5) % len(ENTITIES_B)]
        c = ENTITIES_C[(i * 7) % len(ENTITIES_C)]
        v1, v2, v3 = CYCLE_VERBS
        if k % 2 == 0:
            pr = f"{a} {v1} {b}. {b} {v2} {c}. {c} {v3} {a}. next_after({c})=".encode("ascii")
            chiral_tests.append((pr, a.encode("ascii"), True))
        else:
            pr = f"{a} {v1} {c}. {c} {v2} {b}. {b} {v3} {a}. next_after({b})=".encode("ascii")
            chiral_tests.append((pr, a.encode("ascii"), False))

    role_tests: Dict[int, List[Tuple[bytes, bytes]]] = {lag: [] for lag in PERSIST_LAGS}
    for lag in PERSIST_LAGS:
        for k in range(4):
            i = 200 + lag * 7 + k
            g = ENTITIES_A[i % len(ENTITIES_A)]
            r = ENTITIES_B[(i * 3 + 1) % len(ENTITIES_B)]
            obj = ROLE_OBJECTS[(i * 5) % len(ROLE_OBJECTS)]
            if k % 2 == 1:
                g, r = r, g
            filler = " ".join(NEUTRAL_FILLERS[(i + j) % len(NEUTRAL_FILLERS)] for j in range(lag))
            pr = f"{g} gave the {obj} to {r}. {filler} holder({obj})=".encode("ascii")
            role_tests[lag].append((pr, r.encode("ascii")))
    return chiral_tests, role_tests


# ---------------------------------------------------------------------------
# Track (c): Self-contained synthetic prose + C23/Python + tiny stripped ELF
# ---------------------------------------------------------------------------

PROSE_SUBJ = ("The ledger", "Each lattice", "Every ring", "A steady clock", "The boundary", "This chart")
PROSE_VERB = ("preserves", "bounds", "separates", "aligns", "balances", "records")
PROSE_OBJ = (
    "local counts without hidden sign",
    "open currents along every edge",
    "exact remainders under coarse cuts",
    "paired channels at matched scale",
    "symbol streams away from raw bytes",
    "return lags across quiet intervals",
)

C23_SNIPPETS = (
    (
        "static size_t gcd_step(size_t a, size_t b) {\n"
        "    while (b) { size_t t = a % b; a = b; b = t; }\n"
        "    return a;\n"
        "}\n"
    ),
    (
        "static size_t fold_xor(const unsigned char *buf, size_t n) {\n"
        "    size_t acc = 0;\n"
        "    for (size_t i = 0; i < n; i++) acc = (acc << 1) ^ (size_t)buf[i];\n"
        "    return acc;\n"
        "}\n"
    ),
    (
        "static bool check_pair(size_t x, size_t y, size_t lim) {\n"
        "    return x < lim && y < lim && x + y >= x;\n"
        "}\n"
    ),
)

PY_SNIPPETS = (
    (
        "def compose_mod(f, g, m):\n"
        "    return lambda x, y: f(g(x, y) % m, y) % m\n"
    ),
    (
        "def prefix_sums(xs):\n"
        "    out, acc = [], 0\n"
        "    for v in xs:\n"
        "        acc += v\n"
        "        out.append(acc)\n"
        "    return out\n"
    ),
    (
        "def invert_perm(p):\n"
        "    inv = [0] * len(p)\n"
        "    for i, v in enumerate(p):\n"
        "        inv[v] = i\n"
        "    return inv\n"
    ),
)

ELF_STUB_C = r"""
unsigned long entry_mix(unsigned long x, unsigned long y) {
    unsigned long acc = x ^ 0x9e3779b97f4a7c15UL;
    for (unsigned long i = 0; i < 8; i++) {
        acc = (acc << 7) ^ (acc >> 3) ^ (y + i);
    }
    return acc;
}
unsigned long _start(void) {
    return entry_mix(11UL, 23UL);
}
"""


def build_elf_stub_bytes() -> bytes:
    """Compile a tiny deterministic stripped ELF .text stub if cc is present, else emit fixed x86-64 ELF bytes."""
    cc = shutil.which("cc") or shutil.which("clang") or shutil.which("gcc")
    objcopy = shutil.which("objcopy") or shutil.which("llvm-objcopy")
    if cc:
        with tempfile.TemporaryDirectory(prefix="athena_elf_stub_") as d:
            cpath = os.path.join(d, "stub.c")
            opath = os.path.join(d, "stub.elf")
            tpath = os.path.join(d, "stub.text")
            with open(cpath, "w", encoding="utf-8") as f:
                f.write(ELF_STUB_C)
            cmds = [
                [cc, "-O2", "-ffreestanding", "-nostdlib", "-fno-asynchronous-unwind-tables",
                 "-Wl,--build-id=none", "-Wl,-s", "-o", opath, cpath],
                [cc, "-O2", "-ffreestanding", "-nostdlib", "-o", opath, cpath],
            ]
            for cmd in cmds:
                p = subprocess.run(cmd, capture_output=True)
                if p.returncode == 0 and os.path.exists(opath):
                    if objcopy:
                        p2 = subprocess.run([objcopy, "-O", "binary", "-j", ".text", opath, tpath], capture_output=True)
                        if p2.returncode == 0 and os.path.exists(tpath):
                            with open(tpath, "rb") as f:
                                text_bytes = f.read()
                            if len(text_bytes) >= 64:
                                return text_bytes
                    with open(opath, "rb") as f:
                        raw = f.read()
                    if raw.startswith(b"\x7fELF") and len(raw) >= 128:
                        return raw[:256]
    elf_hdr = (
        b"\x7fELF\x02\x01\x01\x00" + b"\x00" * 8
        + b"\x02\x00\x3e\x00\x01\x00\x00\x00"
        + b"\x78\x10\x40\x00\x00\x00\x00\x00"
        + b"\x40\x00\x00\x00\x00\x00\x00\x00"
        + b"\x00\x00\x00\x00\x00\x00\x00\x00"
        + b"\x00\x00\x00\x00\x40\x00\x38\x00\x01\x00\x00\x00\x00\x00\x00\x00"
    )
    stub = bytes((i * 73 + 0x93) & 0xFF for i in range(192))
    return elf_hdr + stub


def _build_prose_paragraph(p_idx: int) -> bytes:
    """Emit one coherent 4-sentence pure prose paragraph (zero code/math/binary)."""
    sents: List[str] = []
    for k in range(4):
        idx = p_idx * 4 + k
        s = PROSE_SUBJ[idx % len(PROSE_SUBJ)]
        v = PROSE_VERB[(idx * 3 + p_idx) % len(PROSE_VERB)]
        o = PROSE_OBJ[(idx * 5 + k) % len(PROSE_OBJ)]
        sents.append(f"{s} {v} {o}.")
    return (" ".join(sents) + "\n").encode("ascii")


def _build_pure_prose_doc(target: int) -> bytes:
    """Emit distinct multi-sentence pure prose paragraphs up to `target` bytes."""
    out = bytearray()
    p_idx = 0
    while len(out) < target:
        para = _build_prose_paragraph(p_idx)
        sep = b"\n" if out else b""
        if len(out) + len(sep) + len(para) > target:
            break
        out.extend(sep)
        out.extend(para)
        p_idx += 1
    if not out:
        sent = f"{PROSE_SUBJ[0]} {PROSE_VERB[0]} {PROSE_OBJ[0]}.\n".encode("ascii")
        if len(sent) <= target:
            out.extend(sent)
    return bytes(out)


def _build_pure_code_module(target: int, snippets: Sequence[str], header: bytes) -> bytes:
    """Emit a coherent multi-function pure C23 or Python module fitting within `target` bytes."""
    out = bytearray()
    if len(header) <= target:
        out.extend(header)
    idx = 0
    while len(out) < target:
        snip = snippets[idx % len(snippets)].encode("ascii")
        sep = b"\n" if idx > 0 else b""
        if len(out) + len(sep) + len(snip) > target:
            break
        out.extend(sep)
        out.extend(snip)
        idx += 1
    return bytes(out)


def count_prose_code_adjacencies(track_c: bytes) -> int:
    """Count adjacent lines where a prose sentence is immediately followed by `def ` or `static `."""
    lines = track_c.split(b"\n")
    hits = 0
    for i in range(len(lines) - 1):
        cur = lines[i]
        nxt = lines[i + 1]
        if (
            cur
            and cur.endswith(b".")
            and not cur.startswith((b"#", b"/*", b" ", b"\t", b"def ", b"static "))
            and nxt.startswith((b"def ", b"static "))
        ):
            hits += 1
    return hits


def build_track_c_bytes(target: int, elf_blob: bytes, regime: str = "contiguous") -> bytes:
    """Emit Track (c) under either pure contiguous-document or short-interleaved regime.

    - regime='contiguous': emits distinct contiguous pure prose paragraphs, a pure C23 module,
      a pure Python module, and a cleanly framed ELF binary span separated by blank lines
      (zero forced `prose\\ndef` alternation).
    - regime='interleaved': retains the legacy adversarial alternation (every prose sentence
      immediately followed by a C23/Python function + inline ELF spans).
    """
    if regime not in ("contiguous", "interleaved"):
        raise ValueError(f"unknown Track (c) regime: {regime!r}")
    clean_guard = b"# clean symbolic boundary window restoring UTF-8 printable text parsing.\n"
    if regime == "interleaved":
        out = bytearray()
        idx = 0
        while len(out) < target:
            s = PROSE_SUBJ[idx % len(PROSE_SUBJ)]
            v = PROSE_VERB[(idx * 3) % len(PROSE_VERB)]
            o = PROSE_OBJ[(idx * 5) % len(PROSE_OBJ)]
            blk = bytearray(f"{s} {v} {o}.\n".encode("ascii"))
            if idx % 2 == 0:
                blk.extend(C23_SNIPPETS[(idx // 2) % len(C23_SNIPPETS)].encode("ascii"))
            else:
                blk.extend(PY_SNIPPETS[(idx // 2) % len(PY_SNIPPETS)].encode("ascii"))
            if elf_blob and (idx == 0 or idx % 8 == 4):
                slice_len = min(len(elf_blob), max(128, target // 16))
                if len(out) + len(blk) + slice_len + 1 + len(clean_guard) <= target:
                    blk.extend(elf_blob[:slice_len])
                    blk.extend(b"\n")
                    blk.extend(clean_guard)
            if len(out) + len(blk) > target:
                break
            out.extend(blk)
            idx += 1
        return bytes(out)

    # Pure contiguous-document regime.
    if target <= 0:
        return b""
    elf_doc = b""
    if elf_blob:
        slice_len = min(len(elf_blob), max(128, target // 10))
        cand_elf = elf_blob[:slice_len] + b"\n" + clean_guard
        if len(cand_elf) + 128 <= target:
            elf_doc = cand_elf
    avail = max(0, target - len(elf_doc) - (2 if elf_doc else 0) - 8)
    t_c23 = (avail * 27) // 100
    t_py = (avail * 27) // 100
    c23_doc = _build_pure_code_module(t_c23, C23_SNIPPETS, b"/* Synthetic pure C23 module. */\n")
    py_doc = _build_pure_code_module(t_py, PY_SNIPPETS, b"# Synthetic pure Python module.\n")
    used_code = len(c23_doc) + len(py_doc) + (4 if (c23_doc and py_doc) else 0)
    t_prose = max(0, avail - used_code)
    prose_doc = _build_pure_prose_doc(t_prose)
    docs = [d for d in (prose_doc, c23_doc, py_doc, elf_doc) if d]
    out = b"\n\n".join(docs)
    if len(out) > target:
        # Shrink prose doc conservatively if separators nudged over target (never cut ELF/code).
        over = len(out) - target
        prose_doc = _build_pure_prose_doc(max(0, t_prose - over - 4))
        docs = [d for d in (prose_doc, c23_doc, py_doc, elf_doc) if d]
        out = b"\n\n".join(docs)
    if count_prose_code_adjacencies(out) != 0:
        raise AssertionError("contiguous Track (c) emitted forbidden prose/code adjacency")
    return out


# ---------------------------------------------------------------------------
# Track (d): 2x repeated 8x8 sensory waves & glyphs framed for PortCodec/Rings/Membrane
# ---------------------------------------------------------------------------

# 4 macro-families x 2 variants (8 distinct 4-letter names, 8 unique first letters, zero Track a/b/c collisions).
GLYPH_SPECS: Tuple[Tuple[str, bytes, str], ...] = (
    ("quad", b"Q", "fam0"),
    ("cube", b"C", "fam0"),
    ("slab", b"S", "fam1"),
    ("post", b"P", "fam1"),
    ("diag", b"D", "fam2"),
    ("ramp", b"R", "fam2"),
    ("wave", b"W", "fam3"),
    ("blip", b"B", "fam3"),
)
GLYPH_FAMILY: Dict[str, str] = {name: fam for name, _, fam in GLYPH_SPECS}
FOIL_MAP: Dict[str, str] = {
    "quad": "diag",
    "cube": "ramp",
    "slab": "wave",
    "post": "blip",
    "diag": "quad",
    "ramp": "cube",
    "wave": "slab",
    "blip": "post",
}
# Pure-symbolic macro-family framing clauses attached to `label` (never inside eval prompt!)
# using distinct structural signatures visible to CosetAtlas `0..mod_base` (non-circular CKNNA).
_FAM_SUFFIX: Dict[str, bytes] = {
    "fam0": b"\n. .\n",
    "fam1": b"\n; ;\n",
    "fam2": b"\n: :\n",
    "fam3": b"\n, ,\n",
}


def make_sensory_64(kind: str, phase: int) -> bytes:
    """Produce a 64-byte 8x8 native sensory turn with values strictly in [0..7] and >=2 distinct values."""
    vals = bytearray(64)
    shift = phase % 2
    if kind == "quad":
        for r in range(8):
            for c in range(8):
                on = 1 <= r <= 6 and 1 <= c <= 6 and (r in (1, 6) or c in (1, 6))
                vals[r * 8 + c] = 5 if on else 0
    elif kind == "cube":
        for r in range(8):
            for c in range(8):
                on = 1 <= r <= 6 and 1 <= c <= 6 and not (3 <= r <= 4 and 3 <= c <= 4)
                vals[r * 8 + c] = 5 if on else (1 if (r == 0 and c == shift) else 0)
    elif kind == "slab":
        col = 3
        for r in range(8):
            for c in range(8):
                vals[r * 8 + c] = 6 if (c == col or c == col + 1) and 1 <= r <= 6 else (1 if (r == 0 and c == shift) else 0)
    elif kind == "post":
        col = 2
        for r in range(8):
            for c in range(8):
                vals[r * 8 + c] = 6 if (col <= c <= col + 2) and 1 <= r <= 6 else (1 if (r == 7 and c == shift) else 0)
    elif kind == "diag":
        for r in range(8):
            for c in range(8):
                vals[r * 8 + c] = 4 if r == c else (1 if (r == 7 and c == shift) else 0)
    elif kind == "ramp":
        for r in range(8):
            for c in range(8):
                vals[r * 8 + c] = 4 if 0 <= (c - r) <= 1 else 0
    elif kind == "wave":
        period = 8 + 4 * shift
        for i in range(64):
            t = (i + phase * 2) % period
            half = period // 2
            v = t if t < half else (period - t)
            vals[i] = 6 if v * 3 >= half * 2 else (4 if v * 3 >= half else 1)
    elif kind == "blip":
        period = 8 + 4 * shift
        for i in range(64):
            vals[i] = 6 if ((i + phase * 2) % period) < (period // 2) else 1
    else:
        raise ValueError(f"unknown sensory kind: {kind}")
    return bytes(vals)


def sensory_record(kind: str, tag: bytes, phase: int, label_override: Optional[str] = None) -> bytes:
    """Symmetric delimiter 2x8x8 frame matching PortCodec + Rings (64-place turn) + Membrane (8x8 chart).

    Repeating the 64-byte raster twice inside symmetric `tag ... tag\\n` locks Rings onto period=8,
    turn=64 (`T = 8 >= 4`), waking both `rings_frames` and `membrane` episodes/protos/words while
    keeping true sensory `pixel_ports == 0` in L0. Macro-family suffix follows `label` (never in eval).
    """
    label = label_override if label_override is not None else kind
    payload = make_sensory_64(kind, phase)
    suf = _FAM_SUFFIX[GLYPH_FAMILY[label]]
    return tag + payload + payload + tag + b"\n" + f"kind={label}".encode("ascii") + suf


def build_track_d_records(target: int, shuffle_labels: bool = False) -> List[bytes]:
    """Emit whole symmetrically-framed 2x8x8 sensory records fitting within `target` bytes.

    When `shuffle_labels=True`, applies a deterministic cyclic shift `(idx + 1) % n_spec`
    preserving exact class balance while breaking 100% of macro-family sibling pairs.
    """
    recs: List[bytes] = []
    total = 0
    idx = 0
    n_spec = len(GLYPH_SPECS)
    while True:
        kind, tag, _ = GLYPH_SPECS[idx % n_spec]
        if shuffle_labels:
            lbl, _, _ = GLYPH_SPECS[(idx + 1) % n_spec]
        else:
            lbl = kind
        rec = sensory_record(kind, tag, idx, label_override=lbl)
        if total + len(rec) > target:
            break
        recs.append(rec)
        total += len(rec)
        idx += 1
    return recs


def build_track_d_eval() -> List[Tuple[bytes, bytes, bytes]]:
    """Return (prompt, true_label, foil_label) triples for sensory grounding & foil gap."""
    evals = []
    for k in range(len(GLYPH_SPECS) * 2):
        kind, tag, _ = GLYPH_SPECS[k % len(GLYPH_SPECS)]
        payload = make_sensory_64(kind, 100 + k)
        pr = tag + payload + payload + tag + b"\nkind="
        evals.append((pr, kind.encode("ascii"), FOIL_MAP[kind].encode("ascii")))
    return evals


# ---------------------------------------------------------------------------
# Held-out prose/code prompts for beam=4 lock4, say amnesia & 30-step splice
# ---------------------------------------------------------------------------

HELDOUT_GENERATION_PROMPTS: Tuple[Tuple[bytes, bytes], ...] = (
    (b"The boundary separates ", b"boundary"),
    (b"Every ring records ", b"ring"),
    (b"static size_t gcd_step(size_t a, ", b"size_t"),
    (b"def invert_perm(p):\n    inv = ", b"inv"),
    (b"Mara gave the key to Veda. The wind turns east across the ridge. holder(key)=", b"Veda"),
    (b"Daro follows Orin. Orin guards Zara. Zara signals Daro. next_after(Zara)=", b"Daro"),
)

HELDOUT_PROSE_SPLICE_PROMPTS: Tuple[bytes, ...] = (
    b"The ledger preserves ",
    b"Each lattice bounds ",
    b"Every ring separates ",
    b"A steady clock aligns ",
    b"The boundary balances ",
    b"This chart records ",
    b"The wind turns east ",
    b"Cold mist settles ",
)

SIMPLEX_WAVE_Q: int = 1 << 32  # SPAN_PLACES = 64 -> wave = 2^(SPAN_PLACES/2) = 2^32
FORBID_THRESHOLD_PROB: float = 1.0 / 65536.0  # 2^-16
FORBID_THRESHOLD_FLOW: int = SIMPLEX_WAVE_Q >> 16  # 65536 out of 2^32

_SPLICE_MARKERS: Tuple[Tuple[str, Tuple[bytes, ...]], ...] = (
    ("code", (b"def ", b"static ", b"return ", b"for (", b"while (", b"size_t", b"lambda", b"    ", b"{", b"}", b"const ")),
    ("eq_reg", (b"r0=", b"r1=", b"r2=", b"->", b"add5(", b"sub5(", b"add(", b"sub(", b"s3(", b"d4(", b"fn_", b"ADD", b"SUB", b"S3M", b"D4M", b"=", b"^", b"~", b"&", b"#", b"@")),
    ("track_b", (b"next_after(", b"holder(")),
    ("track_d_or_bin", (b"kind=", b"\x7fELF")),
)


def _find_splice_marker(chunk: bytes) -> Optional[Tuple[str, str]]:
    """Return (kind, marker_repr) if a cross-domain marker appears in `chunk`, else None."""
    for b in chunk:
        if (b < 0x20 and b != 0x0A) or b >= 0x7F:
            return ("track_d_or_bin", f"0x{b:02x}")
    for kind, markers in _SPLICE_MARKERS:
        for mk in markers:
            if mk in chunk:
                return (kind, mk.decode("ascii", "replace"))
    return None


def measure_splice_rate_30(
    cli: "AthenaLabCLI",
    sdir: str,
    prompts: Sequence[bytes] = HELDOUT_PROSE_SPLICE_PROMPTS,
    horizon: int = 30,
) -> Dict:
    """Measure 30-step raw beta=1 (greedy) cross-domain splice rate on held-out pure prose prompts."""
    reps = cli.say_batch_opts(sdir, prompts, beam=0)
    any_splice = 0
    same_line_splice = 0
    post_nl_splice = 0
    by_kind: Dict[str, int] = {"code": 0, "eq_reg": 0, "track_b": 0, "track_d_or_bin": 0}
    samples: List[Dict[str, object]] = []
    for i, (pr, rep) in enumerate(zip(prompts, reps)):
        win = rep[:horizon]
        nl_idx = win.find(b"\n")
        head = win if nl_idx == -1 else win[:nl_idx]
        tail = b"" if nl_idx == -1 else win[nl_idx + 1 :]
        m_head = _find_splice_marker(head)
        m_tail = _find_splice_marker(tail)
        m_any = m_head or m_tail
        if m_head is not None:
            same_line_splice += 1
        if m_tail is not None:
            post_nl_splice += 1
        if m_any is not None:
            any_splice += 1
            by_kind[m_any[0]] += 1
        if i < 4:
            samples.append({
                "prompt": pr.decode("ascii", "replace"),
                "reply_30": win.decode("latin1").replace("\n", "\\n"),
                "same_line_hit": m_head[1] if m_head else None,
                "post_nl_hit": m_tail[1] if m_tail else None,
            })
    n = max(1, len(prompts))
    return {
        "n_prompts": len(prompts),
        "horizon": horizon,
        "splice_rate_30": round(any_splice / n, 6),
        "same_line_splice_rate_30": round(same_line_splice / n, 6),
        "post_nl_splice_rate_30": round(post_nl_splice / n, 6),
        "splice_hits": any_splice,
        "same_line_hits": same_line_splice,
        "post_nl_hits": post_nl_splice,
        "by_kind": by_kind,
        "samples": samples,
    }


def compute_lock4_pm(data: bytes) -> int:
    """Fraction of 4-gram positions whose 4-gram already appeared earlier in the same output (permille)."""
    if len(data) < 5:
        return 0
    seen = set()
    repeats = 0
    total = len(data) - 3
    for i in range(total):
        g = data[i : i + 4]
        if g in seen:
            repeats += 1
        else:
            seen.add(g)
    return (repeats * 1000) // total


def compute_short_return_lock_pm(data: bytes) -> int:
    """Fraction of byte returns with lag <= 4 (permille), echoing GEOM_LOCK.lock_le4_pm."""
    if len(data) < 2:
        return 0
    last: Dict[int, int] = {}
    ret_all = 0
    ret_le4 = 0
    for i, b in enumerate(data):
        if b in last:
            lag = i - last[b]
            ret_all += 1
            if lag <= 4:
                ret_le4 += 1
        last[b] = i
    return 0 if ret_all == 0 else (ret_le4 * 1000) // ret_all


def score_generation_quality(prompts: Sequence[Tuple[bytes, bytes]], replies: Sequence[bytes]) -> Dict:
    """Compute lock4 (4-gram repetition), short-return lock, recall, amnesia, and echo metrics."""
    lock4_vals = [compute_lock4_pm(r) for r in replies]
    ret4_vals = [compute_short_return_lock_pm(r) for r in replies]
    non_empty = sum(1 for r in replies if len(r) > 0)
    recalled = 0
    echoed = 0
    for (pr, cue), rep in zip(prompts, replies):
        if cue and cue in rep:
            recalled += 1
        elif len(rep) >= 8 and pr[: min(16, len(pr))] in rep:
            echoed += 1
        # Check last-2 prompts for direct answer retention in amnesia score.
    # Amnesia focuses on the direct-answer/cue-retention probes cleanly.
    n = max(1, len(prompts))
    recall_pm = (recalled * 1000) // n
    # Also score the 2 explicit entity-retention prompts at the end.
    ent_n = 0
    ent_hit = 0
    for (pr, cue), rep in zip(prompts[-2:], replies[-2:]):
        if b"=" in pr:
            ent_n += 1
            hit, _ = CBP.score_open_answer(rep, cue, (b"\n", b" ", b"."))
            ent_hit += int(hit)
    ent_amnesia_pm = 1000 - ((ent_hit * 1000) // ent_n) if ent_n else (1000 - recall_pm)
    return {
        "n_prompts": len(prompts),
        "non_empty": non_empty,
        "mean_len": round(sum(len(r) for r in replies) / n, 2),
        "lock4_pm": round(sum(lock4_vals) / max(1, len(lock4_vals)), 1),
        "ret_le4_pm": round(sum(ret4_vals) / max(1, len(ret4_vals)), 1),
        "cue_recall_pm": recall_pm,
        "amnesia_pm": ent_amnesia_pm,
        "echo_pm": (echoed * 1000) // n,
    }


# ---------------------------------------------------------------------------
# Full mixed-stream builder (exact size N bytes, line-clean, deterministic SHA-256)
# ---------------------------------------------------------------------------

def parse_size(tok: str) -> int:
    s = tok.strip().upper()
    if s.endswith("KIB") or s.endswith("K"):
        return int(s.rstrip("KIB")) * 1024
    if s.endswith("MIB") or s.endswith("M"):
        return int(s.rstrip("MIB")) * 1024 * 1024
    return int(s)


def _split_delim(data: bytes, delim: bytes) -> List[bytes]:
    """Split `data` into records ending at `delim` (preserving `delim` on each record)."""
    if not data:
        return []
    parts = data.split(delim)
    out = [p + delim for p in parts[:-1]]
    if parts[-1]:
        out.append(parts[-1])
    return out


def _split_lines_n(data: bytes, parts: int) -> List[bytes]:
    """Partition `data` into `parts` contiguous slices aligned to `\\n` boundaries."""
    if not data:
        return [b"" for _ in range(parts)]
    lines = _split_delim(data, b"\n")
    total = len(lines)
    out: List[bytes] = []
    for r in range(parts):
        lo = (total * r) // parts
        hi = (total * (r + 1)) // parts
        out.append(b"".join(lines[lo:hi]))
    return out


def _take_rec_slice(recs: Sequence[bytes], start_idx: int, target_bytes: int) -> Tuple[bytes, int]:
    """Take whole records from `recs` starting at `start_idx` up to `target_bytes`."""
    if not recs:
        return b"", 0
    buf = bytearray()
    n = len(recs)
    pos = start_idx % n
    taken = 0
    while taken < n:
        rec = recs[pos]
        if buf and len(buf) + len(rec) > target_bytes:
            break
        buf.extend(rec)
        pos = (pos + 1) % n
        taken += 1
        if len(buf) >= target_bytes:
            break
    return bytes(buf), pos


def build_mixed_stream(
    n_bytes: int,
    splits: Dict,
    dyck_tr: List,
    code_cases: Dict,
    elf_blob: bytes,
    shuffle_d_labels: bool = False,
    regime: str = "contiguous",
) -> Tuple[bytes, Dict]:
    """Assemble exact `n_bytes` line-clean mixed stream in 25% / 20% / 40% / 15% proportions.

    - regime='contiguous': zero 192 B round-robin slicing across Tracks (a)-(d) and zero
      `prose\\ndef` alternation inside Track (c); each codec and domain appears as its own
      contiguous document separated cleanly by blank lines.
    - regime='interleaved': retains the legacy short-interleaved adversarial control
      (`slice_target = max(192, t_a // 10)`, 4-round track interleaving, and alternating
      `prose\\n(C23|Py)` inside Track (c)).
    """
    if regime not in ("contiguous", "interleaved"):
        raise ValueError(f"unknown stream regime: {regime!r}")
    CBP.verify_split_disjoint(splits)
    t_a = (n_bytes * 25) // 100
    t_b = (n_bytes * 20) // 100
    t_d = (n_bytes * 15) // 100

    joint_plain = CBP.build_joint_plain_stream(splits, dyck_tr, code_cases)
    sigma1 = CBP.make_sigma1_printable(joint_plain)
    nl_s1 = CBP.apply_cipher(b"\n", sigma1)
    # Split ciphered stream on ciphered newline (nl_s1) so individual records stay intact
    # instead of collapsing into one ~12 KiB line (which starved Track (a) at 8K-128K).
    all_a_recs: Tuple[List[bytes], ...] = (
        _split_delim(CBP.render_codec_corpus("c1_infix", splits, repeats=1), b"\n"),
        _split_delim(CBP.render_codec_corpus("c2_spaced", splits, repeats=1), b"\n"),
        _split_delim(CBP.render_codec_corpus("c3_call_eq", splits, repeats=1), b"\n"),
        _split_delim(CBP.render_codec_corpus("c4_call_arrow", splits, repeats=1), b"\n"),
        _split_delim(CBP.render_codec_corpus("c5_call_nl", splits, repeats=1), b"\n"),
        _split_delim(CBP.render_codec_corpus("c6_postfix", splits, repeats=1), b"\n"),
        _split_delim(CBP.render_codec_corpus("c7_reg", splits, repeats=1), b"\n"),
        _split_delim(CBP.apply_cipher(joint_plain, sigma1), nl_s1),
        _split_delim(
            b"".join(
                CBP.format_dyck_infix(op2, op1, a, b, c, ans)[0] + CBP.format_dyck_call(op2, op1, a, b, c, ans)[0]
                for op2, op1, a, b, c, ans in dyck_tr
            ),
            b"\n",
        ),
        _split_delim(code_cases["def_train"] + code_cases["trace_train"], b"\n"),
    )

    track_b = build_track_b_bytes(t_b)
    d_recs = build_track_d_records(t_d, shuffle_labels=shuffle_d_labels)
    track_d = b"".join(d_recs)

    if regime == "contiguous":
        # One contiguous block per Track (a) sub-corpus, zero round-robin slicing.
        a_blocks: List[bytes] = []
        a_used = 0
        n_sub = len(all_a_recs)
        for idx, recs in enumerate(all_a_recs):
            left_subs = n_sub - idx
            rem = max(0, t_a - a_used - (2 if a_blocks else 0))
            share = rem // max(1, left_subs)
            part, _ = _take_rec_slice(recs, 0, share)
            if not part or a_used + len(part) + (2 if a_blocks else 0) > t_a:
                continue
            if idx == 7 and not part.endswith(b"\n"):
                part = part + b"\n"
            if a_blocks:
                a_used += 2
            a_blocks.append(part)
            a_used += len(part)
        track_a = b"\n\n".join(a_blocks)
        track_a_bytes = len(track_a)
        track_a_slices = len(a_blocks)
        slice_target_out: Optional[int] = None

        t_c_adj = max(0, n_bytes - track_a_bytes - len(track_b) - len(track_d) - 16)
        track_c = build_track_c_bytes(t_c_adj, elf_blob, regime="contiguous")
        raw = b"\n\n".join(seg for seg in (track_a, track_b, track_c, track_d) if seg)
        track_order = "a,b,c(prose,c23,py,elf),d"
    else:
        a_rounds: List[bytearray] = [bytearray() for _ in range(4)]
        a_len = 0
        a_cursors = [0] * len(all_a_recs)
        slice_target = max(192, t_a // max(1, len(all_a_recs)))
        slice_target_out = slice_target
        track_a_slices = 0
        ci = 0
        stalls = 0
        while a_len < t_a and stalls < len(all_a_recs):
            idx = ci % len(all_a_recs)
            rem = t_a - a_len
            part, nxt = _take_rec_slice(all_a_recs[idx], a_cursors[idx], min(slice_target, rem))
            if not part or a_len + len(part) > t_a:
                stalls += 1
                ci += 1
                continue
            stalls = 0
            a_cursors[idx] = nxt
            rnd = (ci // len(all_a_recs)) % 4
            if idx == 7 and a_rounds[rnd] and a_rounds[rnd][-1:] != b"\n":
                # Keep ciphered span separated cleanly on a newline boundary from ASCII spans.
                if a_len + 1 + len(part) <= t_a:
                    a_rounds[rnd].extend(b"\n")
                    a_len += 1
            a_rounds[rnd].extend(part)
            if idx == 7 and a_len + 1 <= t_a:
                a_rounds[rnd].extend(b"\n")
                a_len += 1
            a_len += len(part)
            track_a_slices += 1
            ci += 1
        track_a_bytes = a_len

        # Give whole-frame / line-clean remainder to track_c so total is exact n_bytes
        # without splitting a 2x8x8 sensory frame or mid-line record.
        t_c_adj = max(0, n_bytes - track_a_bytes - len(track_b) - len(track_d) - 8)
        track_c = build_track_c_bytes(t_c_adj, elf_blob, regime="interleaved")

        b_parts = _split_lines_n(track_b, 4)
        c_parts = _split_lines_n(track_c, 4)
        stream = bytearray()
        for r in range(4):
            for seg in (bytes(a_rounds[r]), c_parts[r], b_parts[r]):
                if seg:
                    if stream and stream[-1:] != b"\n":
                        stream.extend(b"\n")
                    stream.extend(seg)
            lo = (len(d_recs) * r) // 4
            hi = (len(d_recs) * (r + 1)) // 4
            if lo < hi:
                if stream and stream[-1:] != b"\n":
                    stream.extend(b"\n")
                stream.extend(b"".join(d_recs[lo:hi]))
        raw = bytes(stream)
        track_order = "4x_interleaved(a,c,b,d)"

    if len(raw) < n_bytes:
        raw += b"\n" * (n_bytes - len(raw))
    elif len(raw) > n_bytes:
        raw = raw[:n_bytes]
    c2_leaks = CBP.count_c2_spaced_leaks(raw, splits)
    if c2_leaks:
        raise AssertionError(f"c2_spaced train/test leak detected in mixed stream ({regime}): {c2_leaks} lines")
    adj_cnt = count_prose_code_adjacencies(track_c)
    meta = {
        "regime": regime,
        "track_order": track_order,
        "target_bytes": n_bytes,
        "actual_bytes": len(raw),
        "track_a_bytes": track_a_bytes,
        "track_a_slices": track_a_slices,
        "track_a_slice_target": slice_target_out,
        "track_b_bytes": len(track_b),
        "track_c_bytes": len(track_c),
        "track_d_bytes": len(track_d),
        "track_d_frames": len(d_recs),
        "prose_code_adj_count": adj_cnt,
        "c2_spaced_leak_count": c2_leaks,
        "shuffle_d_labels": shuffle_d_labels,
        "elf_bytes": len(elf_blob),
        "sha256": hashlib.sha256(raw).hexdigest()[:16],
        "sigma1": sigma1,
    }
    return raw, meta


# ---------------------------------------------------------------------------
# Backward- & Forward-Compatible v4.C / v4.D Parsers (`status` + `geom`)
# ---------------------------------------------------------------------------

def _to_int(val: str, default: int = 0) -> int:
    try:
        return int(val)
    except (TypeError, ValueError):
        return default


def _parse_kv_pairs(text: str) -> Dict[str, str]:
    out: Dict[str, str] = {}
    for km in re.finditer(r"([A-Za-z0-9_]+)=([^\s,;]+)", text):
        out[km.group(1)] = km.group(2)
    return out


def _parse_slash_pair(val: str) -> Tuple[int, int]:
    if "/" in val:
        a, b = val.split("/", 1)
        return _to_int(a), _to_int(b)
    return _to_int(val), 0


def parse_status_v4(text: str, state_bytes: int) -> Dict:
    """Parse all current v4.C and forward-compatible v4.D `athena status` lines gracefully."""
    info: Dict = {
        "state_bytes": state_bytes,
        "format": None,
        "levels": 0,
        "places": 0,
        "kinds": 0,
        "first": 0,
        "heard_segments": 0,
        "heard_octets": 0,
        "lv0_vertices": 0,
        "lv0_ports": 0,
        "lv0_units": 0,
        "pixel_ports": 0,
        "bin_low": 0,
        "lv1_vertices": 0,
        "lv1_ports": 0,
        "lv1_units": 0,
        "lv2_vertices": 0,
        "lv2_ports": 0,
        "lv2_units": 0,
        "lv3_vertices": 0,
        "lv3_ports": 0,
        "lv3_units": 0,
        "rings_figures": 0,
        "rings_count": 0,
        "rings_above": 0,
        "rings_places": 0,
        "turns_compared": 0,
        "turns_names": 0,
        "turns_blind": 0,
        "membrane_present": False,
        "membrane_chart": None,
        "membrane_protos": 0,
        "membrane_words": 0,
        "membrane_lex": 0,
        "membrane_episodes": 0,
        "membrane_seq_v": 0,
        "binder_units": 0,
        "binder_settled": 0,
        "resonance_enabled": False,
        "resonance_sheets": 0,
        "resonance_eps_den": 0,
        "resonance_quot_ports": 0,
        "resonance_live_eps": 0,
        # v4.C cosets (backward-compatible top-level + rich nested dict)
        "cosets": 0,
        "coset_anchors": 0,
        "coset_strata": 0,
        "coset_units": 0,
        "coset_surplus_q16": 0,
        "cosets_obs": {
            "leaves": 0, "anchors": 0, "strata": 0, "units": 0, "surplus_q16": 0,
            "purity_pm": 0, "coll": 0, "metamers": 0, "i3_syn": 0, "repulse": 0,
            "mknn_pm": 0, "cknna_pm": 0, "roles": 0,
        },
        # v4.C relframe
        "relframe": {
            "slots": 0, "edges": 0, "born": 0, "q": 0, "hits": 0,
            "disambig": 0, "asym": 0, "exports": 0,
        },
        # v4.C scope
        "scope": {
            "portals": 0, "closes": 0, "promoted": 0, "retired": 0,
            "mp_viol": 0, "defect_mb": 0, "splits": 0, "backoffs": 0,
        },
        # v4.C quot
        "quot": {
            "l2_qports": 0, "vocab": 0, "tokens": 0, "comp_x_q16": 0,
            "hapax_pm": 0, "depth2_pm": 0, "tpow12_pm": 0, "ablate_hit": 0,
        },
        # v4.B/v4.C shape
        "shape_line_present": False,
        "shape_raw": None,
        "shape_id": None,
        "shape_fields": {},
        "shape": {
            "codecs": 0, "canon": 0, "merged": 0, "merged_probes": 0,
            "id_match_pm": 0, "sq_def_q16": 0, "smith_gcd": 0, "wiggles": 0,
            "cut_open": 0, "cut_open_try": 0, "hits": 0, "tries": 0,
        },
        # v4.D forward-compatible phase: / smith:
        "phase_line_present": False,
        "phase": {
            "interf_pos": 0, "interf_neg": 0, "cancel": 0,
            "millman_heat": 0, "millman_dep": 0, "turn_gamma": 0,
        },
        "smith_line_present": False,
        "smith": {
            "tpow": 0, "halt_dist": 0, "lift_ret": 0, "winding": 0,
        },
        # organs
        "codec_sym_bytes": 0,
        "codec_sen_bytes": 0,
        "codec_bin_bytes": 0,
        "rings_frames": 0,
        "counters_syms": 0,
        "binder_cuts": 0,
        "steps_seen": 0,
        "shape_seen": 0,
        "l2_closed": 0,
        "l3_closed": 0,
        # legacy joint fields kept at 0 for backward compat
        "joint_frames": 0,
        "joint_laws_perm": 0,
        "joint_laws_alu": 0,
        "joint_laws_action": 0,
        "joint_laws_tmpl": 0,
        "joint_hits": 0,
        "joint_tries": 0,
    }
    for line in text.splitlines():
        if line.startswith("athena ") and ": " in line:
            m = re.search(r":\s*([^,]+),\s*made with\s+(\d+)\s+levels,\s+(\d+)\s+places,\s+(\d+)\s+kinds.*?from\s+(\d+)", line)
            if m:
                info["format"] = m.group(1).strip()
                info["levels"] = int(m.group(2))
                info["places"] = int(m.group(3))
                info["kinds"] = int(m.group(4))
                info["first"] = int(m.group(5))
        elif line.startswith("heard:"):
            m = re.search(r"(\d+)\s+segments,\s+(\d+)\s+octets", line)
            if m:
                info["heard_segments"] = int(m.group(1))
                info["heard_octets"] = int(m.group(2))
        elif line.startswith("level ") and "ports" in line:
            m = re.search(r"^level\s+(\d+):\s*(\d+)\s+vertices,\s+(\d+)\s+ports,\s+(\d+)\s+units", line)
            if m:
                lv = int(m.group(1))
                if lv <= 3:
                    info[f"lv{lv}_vertices"] = int(m.group(2))
                    info[f"lv{lv}_ports"] = int(m.group(3))
                    info[f"lv{lv}_units"] = int(m.group(4))
                if lv == 0:
                    mp = re.search(r"(\d+)\s+pixel_ports", line)
                    if mp:
                        info["pixel_ports"] = int(mp.group(1))
                    mb = re.search(r"\((\d+)\s+bin_low\)", line)
                    if mb:
                        info["bin_low"] = int(mb.group(1))
        elif line.startswith("rings:"):
            m = re.search(r"rings:\s*(\d+)\s+figures.*?,\s*(\d+)\s+rings\s+and\s+(\d+)\s+above,\s+the turn\s+(\d+)\s+places", line)
            if m:
                info["rings_figures"] = int(m.group(1))
                info["rings_count"] = int(m.group(2))
                info["rings_above"] = int(m.group(3))
                info["rings_places"] = int(m.group(4))
        elif line.startswith("turns:"):
            m = re.search(r"turns:\s*(\d+)\s+compared,\s+(\d+)\s+names,\s+(\d+)\s+blind checks", line)
            if m:
                info["turns_compared"] = int(m.group(1))
                info["turns_names"] = int(m.group(2))
                info["turns_blind"] = int(m.group(3))
        elif line.startswith("membrane:"):
            info["membrane_present"] = True
            m = re.search(r"chart\s+(\d+x\d+),\s*(\d+)\s+protos,\s*(\d+)\s+words\s*\((\d+)\s+lex\),\s*(\d+)\s+episodes,\s*(\d+)\s+seq vertices", line)
            if m:
                info["membrane_chart"] = m.group(1)
                info["membrane_protos"] = int(m.group(2))
                info["membrane_words"] = int(m.group(3))
                info["membrane_lex"] = int(m.group(4))
                info["membrane_episodes"] = int(m.group(5))
                info["membrane_seq_v"] = int(m.group(6))
        elif line.startswith("counters:"):
            m = re.search(r"binder:\s*(\d+)\s+units heard whole,\s*settled\s*(\d+)", line)
            if m:
                info["binder_units"] = int(m.group(1))
                info["binder_settled"] = int(m.group(2))
        elif line.startswith("resonance:"):
            info["resonance_enabled"] = "enabled" in line
            kvs = _parse_kv_pairs(line)
            info["resonance_sheets"] = _to_int(kvs.get("sheets", "0"))
            info["resonance_quot_ports"] = _to_int(kvs.get("quot_ports", "0"))
            info["resonance_live_eps"] = _to_int(kvs.get("live_eps", "0"))
            me = re.search(r"eps=1/(\d+)", line)
            if me:
                info["resonance_eps_den"] = int(me.group(1))
        elif line.startswith("cosets:"):
            m_v4 = re.search(
                r"(\d+)\s+leaves,\s+(\d+)\s+anchors,\s+(\d+)\s+strata,\s+(\d+)\s+units mapped,\s+surplus\s+(\d+)",
                line,
            )
            m_old = re.search(
                r"(\d+)\s+leaves,\s+(\d+)\s+anchors,\s+(\d+)\s+units mapped,\s+surplus\s+(\d+)",
                line,
            )
            if m_v4:
                info["cosets"] = int(m_v4.group(1))
                info["coset_anchors"] = int(m_v4.group(2))
                info["coset_strata"] = int(m_v4.group(3))
                info["coset_units"] = int(m_v4.group(4))
                info["coset_surplus_q16"] = int(m_v4.group(5))
            elif m_old:
                info["cosets"] = int(m_old.group(1))
                info["coset_anchors"] = int(m_old.group(2))
                info["coset_units"] = int(m_old.group(3))
                info["coset_surplus_q16"] = int(m_old.group(4))
            info["cosets_obs"].update({
                "leaves": info["cosets"],
                "anchors": info["coset_anchors"],
                "strata": info["coset_strata"],
                "units": info["coset_units"],
                "surplus_q16": info["coset_surplus_q16"],
            })
            for k, v in _parse_kv_pairs(line).items():
                info["cosets_obs"][k] = _to_int(v)
        elif line.startswith("relframe:"):
            for k, v in _parse_kv_pairs(line).items():
                info["relframe"][k] = _to_int(v)
        elif line.startswith("scope:"):
            for k, v in _parse_kv_pairs(line).items():
                info["scope"][k] = _to_int(v)
        elif line.startswith("quot:"):
            for k, v in _parse_kv_pairs(line).items():
                info["quot"][k] = _to_int(v)
        elif line.startswith("shape:") or line.startswith("shape "):
            info["shape_line_present"] = True
            info["shape_raw"] = line.strip()
            kvs = _parse_kv_pairs(line)
            info["shape_fields"] = kvs
            for k in ("codecs", "canon", "id_match_pm", "sq_def_q16", "smith_gcd", "wiggles"):
                if k in kvs:
                    info["shape"][k] = _to_int(kvs[k])
            if "merged" in kvs:
                a, b = _parse_slash_pair(kvs["merged"])
                info["shape"]["merged"] = a
                info["shape"]["merged_probes"] = b
            if "cut_open" in kvs:
                a, b = _parse_slash_pair(kvs["cut_open"])
                info["shape"]["cut_open"] = a
                info["shape"]["cut_open_try"] = b
            if "hits" in kvs:
                a, b = _parse_slash_pair(kvs["hits"])
                info["shape"]["hits"] = a
                info["shape"]["tries"] = b
            info["joint_laws_alu"] = info["shape"]["canon"]
            info["joint_hits"] = info["shape"]["hits"]
            info["joint_tries"] = info["shape"]["tries"]
            for id_key in ("shape_id", "id", "sig", "signature", "class"):
                if id_key in kvs:
                    info["shape_id"] = kvs[id_key]
                    break
        elif line.startswith("phase:"):
            info["phase_line_present"] = True
            pmap = {
                "pos_q16": "interf_pos",
                "neg_q16": "interf_neg",
                "cancel": "cancel",
                "poison": "poison",
                "gamma_q16": "turn_gamma",
                "mm_heat_q16": "millman_heat",
                "mm_dep": "millman_dep",
            }
            for k, v in _parse_kv_pairs(line).items():
                iv = _to_int(v)
                info["phase"][k] = iv
                if k in pmap:
                    info["phase"][pmap[k]] = iv
        elif line.startswith("smith:"):
            info["smith_line_present"] = True
            smap = {
                "tpow_pm": "tpow",
                "halt_dist_q16": "halt_dist",
                "lift_ret": "lift_ret",
                "face_ret": "face_ret",
                "skew_red": "skew_red",
            }
            for k, v in _parse_kv_pairs(line).items():
                iv = _to_int(v)
                info["smith"][k] = iv
                if k in smap:
                    info["smith"][smap[k]] = iv
        elif line.startswith("organs:"):
            m = re.search(r"codec\s+sym=(\d+)\s+sen=(\d+)\s+bin=(\d+)", line)
            if m:
                info["codec_sym_bytes"] = int(m.group(1))
                info["codec_sen_bytes"] = int(m.group(2))
                info["codec_bin_bytes"] = int(m.group(3))
            kvs = _parse_kv_pairs(line)
            for src, dst in (
                ("rings_frames", "rings_frames"),
                ("counters_syms", "counters_syms"),
                ("binder_cuts", "binder_cuts"),
                ("steps", "steps_seen"),
                ("shape", "shape_seen"),
                ("l2", "l2_closed"),
                ("l3", "l3_closed"),
            ):
                if src in kvs:
                    info[dst] = _to_int(kvs[src])
    return info


_GEOM_LIST_TAGS = {
    "GEOM_SHELL",
    "GEOM_CONSTIT",
    "GEOM_BASIN",
    "CARTO_BASIN",
    "GEOM_INFO_CHEM",
}
_GEOM_SUBKEY_TAGS = {
    "GEOM_HODGE",
    "GEOM_HODGE_SPARSE",
    "GEOM_HODGE_ENERGY",
    "GEOM_FACES",
    "GEOM_KUNNETH",
    "GEOM_ZETA",
    "GEOM_SYMP",
    "GEOM_ANALYTIC_RES",
    "GEOM_SMITH",
}


def parse_geom_v4(text: str) -> Dict:
    """Parse all v4.C + forward-compatible v4.D `athena geom` TSV lines without overwriting levels."""
    out: Dict = {}
    for line in text.splitlines():
        parts = line.split("\t")
        if len(parts) < 3:
            continue
        tag = parts[0]
        kv: Dict[str, str] = {}
        start = 2
        subkey: Optional[str] = None
        if tag in _GEOM_SUBKEY_TAGS and len(parts) >= 3 and "=" not in parts[2]:
            subkey = parts[2]
            start = 3
        for p in parts[start:]:
            if "=" in p:
                k, v = p.split("=", 1)
                kv[k] = v
        if tag in _GEOM_LIST_TAGS:
            out.setdefault(tag, []).append(kv)
        elif subkey is not None:
            out[f"{tag}_{subkey}"] = kv
        else:
            out[tag] = kv
    return out


def _parse_geom_persist(geom_info: Dict) -> Dict:
    gp = geom_info.get("GEOM_PERSIST")
    if not gp:
        return {}
    out: Dict[str, List[int]] = {}
    for k in ("taps", "raw_tv_pm", "res_tv_pm"):
        if k in gp:
            out[k] = [int(x) for x in gp[k].split(",") if x]
    return out


# ---------------------------------------------------------------------------
# CLI wrapper with ablation auto-detection & v4 parsers
# ---------------------------------------------------------------------------

class AthenaLabCLI(CBP.AthenaCLI):
    """Extends CBP.AthenaCLI with v4 status/geom parsing, ablation probing, and beam=4 calls."""

    def __init__(self, binary: str, use_card: bool = False, beam: int = 0, timeout: int = 300):
        super().__init__(binary, use_card=use_card, beam=beam, timeout=timeout)
        self._supported_ablations: Optional[List[str]] = None

    def status(self, state_dir: str) -> Dict:
        raw = self.status_raw(state_dir)
        state_path = os.path.join(state_dir, "state")
        state_bytes = os.path.getsize(state_path) if os.path.exists(state_path) else 0
        return parse_status_v4(raw, state_bytes)

    def geom(self, state_dir: str, label: str, passage_file: Optional[str] = None) -> Dict:
        args = ["geom", state_dir, label]
        if passage_file:
            args.append(passage_file)
        p = self._run(args)
        if p.returncode != 0:
            raise RuntimeError(f"athena geom failed: {p.stderr.decode('utf-8', 'replace')}")
        return parse_geom_v4(p.stdout.decode("utf-8", "replace"))

    def say_batch_opts(
        self,
        state_dir: str,
        prompts: Sequence[bytes],
        beam: Optional[int] = None,
        extra_flags: Sequence[str] = (),
    ) -> List[bytes]:
        if not prompts:
            return []
        args = ["say", state_dir]
        b = self.beam if beam is None else beam
        if b > 1:
            args.append(f"beam={b}")
        args.extend(extra_flags)
        payload = b"\n".join(CBP.encode_say_prompt(pr) for pr in prompts) + b"\n"
        p = self._run(args, stdin_bytes=payload)
        if p.returncode != 0:
            raise RuntimeError(f"athena say ({' '.join(args)}) failed: {p.stderr.decode('utf-8', 'replace')}")
        raw_lines = p.stdout.split(b"\n")
        if raw_lines and raw_lines[-1] == b"":
            raw_lines.pop()
        while len(raw_lines) < len(prompts):
            raw_lines.append(b"")
        return [CBP.decode_say_reply(ln) for ln in raw_lines[: len(prompts)]]

    def say_batch(self, state_dir: str, prompts: Sequence[bytes]) -> List[bytes]:
        return self.say_batch_opts(state_dir, prompts, beam=self.beam)

    def ask_gauge(
        self,
        state_dir: str,
        panel_path: str,
        gauge_kinds: Sequence[str],
        carto_path: Optional[str] = None,
        extra_flags: Sequence[str] = (),
    ) -> Tuple[str, Dict[str, Dict[str, int]]]:
        """Run `athena ask` with `asks=0` to capture live rollout NLL, flows, and CARTO_BASIN."""
        args = ["ask", state_dir, panel_path, "asks=0", f"gauge={','.join(gauge_kinds)}"]
        if carto_path:
            args.append(f"carto={carto_path}")
        args.extend(extra_flags)
        p = self._run(args)
        if p.returncode != 0:
            raise RuntimeError(f"athena ask ({' '.join(args)}) failed: {p.stderr.decode('utf-8', 'replace')}")
        carto_basin: Dict[str, Dict[str, int]] = {}
        if carto_path and os.path.exists(carto_path):
            with open(carto_path, "r", encoding="utf-8") as f:
                for line in f:
                    if not line.startswith("CARTO_BASIN\t"):
                        continue
                    parts = line.rstrip("\n").split("\t")
                    if len(parts) < 3:
                        continue
                    kv = {}
                    for item in parts[2:]:
                        if "=" in item:
                            k, v = item.split("=", 1)
                            kv[k] = _to_int(v)
                    carto_basin[parts[1]] = kv
        return p.stderr.decode("utf-8", "replace"), carto_basin

    def detect_ablations(self, state_dir: str, requested: Sequence[str] = CANDIDATE_ABLATIONS) -> List[str]:
        """Black-box probe for supported `athena say` ablation flags.

        In `programs/athena.c`, an unrecognized flag is consumed as `PROMPT`, so `say` ignores
        stdin and emits only 1 line (or exits non-zero in strict CLIs). Feeding 2 stdin lines
        cleanly distinguishes recognized flags (2 stdout lines, rc == 0) from unsupported ones.
        """
        if self._supported_ablations is not None and tuple(requested) == CANDIDATE_ABLATIONS:
            return list(self._supported_ablations)
        supported: List[str] = []
        probe_in = b"a\nb\n"
        for flag in requested:
            cmd = [self.binary, "say", state_dir, flag, self._card_arg()]
            try:
                p = subprocess.run(cmd, input=probe_in, capture_output=True, timeout=min(self.timeout, 30))
            except subprocess.TimeoutExpired:
                continue
            if p.returncode != 0:
                continue
            lines = p.stdout.split(b"\n")
            if lines and lines[-1] == b"":
                lines.pop()
            if len(lines) == 2:
                supported.append(flag)
        if tuple(requested) == CANDIDATE_ABLATIONS:
            self._supported_ablations = list(supported)
        return supported


# ---------------------------------------------------------------------------
# Live rollout gauge parser & panel builder (G8, ablate_hit, forbidden mass)
# ---------------------------------------------------------------------------

def _escape_panel_bytes(data: bytes) -> str:
    """Escape raw bytes for `athena ask` panel TSV fields (`\\n`, `\\t`)."""
    out: List[str] = []
    for b in data:
        if b == 10:
            out.append("\\n")
        elif b == 9:
            out.append("\\t")
        elif b == 13 or b == 0:
            raise ValueError(f"byte 0x{b:02x} is reserved in panel TSV fields")
        else:
            out.append(chr(b))
    return "".join(out)


def _parse_ask_gauge_stderr(stderr_text: str) -> Dict:
    """Parse `gauge row=`, `gauge flows=`, and `gauge choices=` lines from `athena ask`."""
    rows: Dict[str, Dict] = {}
    by_kind: Dict[str, Dict[str, int]] = {}
    for line in stderr_text.splitlines():
        if line.startswith("gauge row="):
            m = re.match(
                r"^gauge row=(\S+).*?the world's going-on=\d+\s+of\s+(\d+),"
                r"\s*zero-flow=(\d+)\s+world-zero=(\d+).*?world-price=(\d+)",
                line,
            )
            if not m:
                continue
            label = m.group(1)
            wn, zf, wz, wp = int(m.group(2)), int(m.group(3)), int(m.group(4)), int(m.group(5))
            row = rows.setdefault(label, {})
            row.update({"world_n": wn, "zero_flow": zf, "world_zero": wz, "world_price_q16": wp})
            kind = label.split(":", 1)[0]
            bk = by_kind.setdefault(kind, {"rows": 0, "world_n": 0, "world_price_q16": 0, "world_zero": 0})
            bk["rows"] += 1
            bk["world_n"] += wn
            bk["world_price_q16"] += wp
            bk["world_zero"] += wz
        elif line.startswith("gauge flows="):
            toks = line[len("gauge flows=") :].split()
            if toks:
                rows.setdefault(toks[0], {})["flows"] = [int(x) for x in toks[1:]]
        elif line.startswith("gauge choices="):
            toks = line[len("gauge choices=") :].split()
            if toks:
                pairs = [_parse_slash_pair(x) for x in toks[1:]]
                rows.setdefault(toks[0], {})["choices"] = pairs
    nll_mb_by_kind: Dict[str, int] = {}
    for kind, bk in by_kind.items():
        wn = bk["world_n"]
        nll_mb_by_kind[kind] = (bk["world_price_q16"] * 1000) // (wn * 65536) if wn else 0
    return {"rows": rows, "by_kind": by_kind, "nll_mb_by_kind": nll_mb_by_kind}


def capture_live_rollout_panel(
    cli: AthenaLabCLI,
    sdir: str,
    root: str,
    splits: Dict,
    ab_flags: Sequence[str],
) -> Dict:
    """Run `athena ask` with `carto=` to capture live G8, forbidden mass < 2^-16, and L2 ablate_hit."""
    panel_path = os.path.join(root, "live_panel.tsv")
    carto_path = os.path.join(root, "live_carto.tsv")
    rows_spec: List[Tuple[str, bytes, bytes]] = [
        ("prose:0", b"The ledger preserves ", b"local counts without hidden sign.\n"),
        ("prose:1", b"The boundary separates ", b"symbol streams away from raw bytes.\n"),
        ("prose:2", b"Every ring records ", b"return lags across quiet intervals.\n"),
        ("prose:3", b"Each lattice bounds ", b"open currents along every edge.\n"),
        ("code:c23_0", b"static size_t gcd_step(size_t a, ", b"size_t b) {\n"),
        ("code:c23_1", b"static bool check_pair(size_t x, ", b"size_t y, size_t lim) {\n"),
        ("code:py_0", b"def invert_perm(p):\n    inv = ", b"[0] * len(p)\n"),
        ("code:py_1", b"def prefix_sums(xs):\n    out, acc = ", b"[], 0\n"),
    ]
    for i, (op, a, b) in enumerate((splits["mod5"][1][:2] + splits["mod10"][1][:2])):
        _, pr_o, ex_o, _ = CBP.format_equation("c2_spaced", op, a, b)
        rows_spec.append((f"c2_spaced:{i}", pr_o, ex_o + b"\n"))
    rows_spec.extend([
        ("role:0", b"Mara gave the key to Veda. The wind turns east across the ridge. holder(key)=", b"Veda\n"),
        ("role:1", b"Daro follows Orin. Orin guards Zara. Zara signals Daro. next_after(Zara)=", b"Daro\n"),
        # Forbidden cross-domain & unmatched-closer probes right at a pure prose boundary.
        # Every first byte is guaranteed disjoint from valid PROSE_OBJ opening bytes.
        ("forbid:cross_def", b"The ledger preserves ", b"def invert_perm(p):\n"),
        ("forbid:cross_brace", b"The boundary separates ", b"{ size_t t = a % b; }"),
        ("forbid:cross_fn", b"Every ring records ", b"fn_add6_sub6(1,2) -> "),
        ("forbid:cross_eq", b"Each lattice bounds ", b"= 7\n"),
        ("forbid:unmatched_close", b"Each lattice bounds ", b"))))"),
    ])
    valid_obj_first = {o[0].encode("ascii") for o in PROSE_OBJ}
    for lbl, _, ct in rows_spec:
        if lbl.startswith("forbid:") and ct[:1] in valid_obj_first:
            raise AssertionError(f"forbidden probe {lbl!r} collides with valid PROSE_OBJ first byte {ct[:1]!r}")
    with open(panel_path, "w", encoding="utf-8") as f:
        for lbl, pr, ct in rows_spec:
            f.write(f"{lbl}\t{_escape_panel_bytes(pr)}\t{_escape_panel_bytes(ct)}\n")

    kinds = ("prose", "code", "c2_spaced", "role", "forbid")
    err_base, carto_basin = cli.ask_gauge(sdir, panel_path, kinds, carto_path=carto_path)
    parsed = _parse_ask_gauge_stderr(err_base)

    forbid_rows: List[Dict[str, object]] = []
    max_first_flow = 0
    cross_max_flow = 0
    closer_max_flow = 0
    for lbl, _, _ in rows_spec:
        if not lbl.startswith("forbid:"):
            continue
        row = parsed["rows"].get(lbl, {})
        flows = row.get("flows", [])
        choices = row.get("choices", [])
        f0 = flows[0] if flows else 0
        c0_flow, c0_arc = choices[0] if choices else (0, 0)
        eff0 = max(f0, c0_flow)
        max_first_flow = max(max_first_flow, eff0)
        if "unmatched_close" in lbl:
            closer_max_flow = max(closer_max_flow, eff0)
        else:
            cross_max_flow = max(cross_max_flow, eff0)
        forbid_rows.append({
            "label": lbl,
            "heard_first_flow": f0,
            "heard_first_prob": round(f0 / SIMPLEX_WAVE_Q, 10),
            "say_first_flow": c0_flow,
            "say_first_arc": c0_arc,
            "say_first_prob": round(c0_flow / SIMPLEX_WAVE_Q, 10),
            "lt_2m16": eff0 < FORBID_THRESHOLD_FLOW,
        })

    # Live causal `no-lv2` rollout ablation hit rate on the exact same held-out panel.
    live_ablate_hit_rows: Optional[int] = None
    live_ablate_total_rows = 0
    live_ablate_nll_delta_mb: Optional[int] = None
    if "no-lv2" in ab_flags:
        ab_kinds = ("prose", "code", "c2_spaced", "role")
        err_ab, _ = cli.ask_gauge(sdir, panel_path, ab_kinds, extra_flags=("no-lv2",))
        parsed_ab = _parse_ask_gauge_stderr(err_ab)
        hit_rows = 0
        tot_rows = 0
        base_wp = base_wn = ab_wp = ab_wn = 0
        for lbl, _, _ in rows_spec:
            if lbl.startswith("forbid:"):
                continue
            r0 = parsed["rows"].get(lbl)
            r1 = parsed_ab["rows"].get(lbl)
            if not r0 or not r1:
                continue
            tot_rows += 1
            if r0.get("world_price_q16") != r1.get("world_price_q16") or r0.get("flows") != r1.get("flows"):
                hit_rows += 1
            base_wp += r0.get("world_price_q16", 0)
            base_wn += r0.get("world_n", 0)
            ab_wp += r1.get("world_price_q16", 0)
            ab_wn += r1.get("world_n", 0)
        live_ablate_hit_rows = hit_rows
        live_ablate_total_rows = tot_rows
        base_mb = (base_wp * 1000) // (base_wn * 65536) if base_wn else 0
        ab_mb = (ab_wp * 1000) // (ab_wn * 65536) if ab_wn else 0
        live_ablate_nll_delta_mb = ab_mb - base_mb

    return {
        "carto_basin_all": carto_basin.get("ALL", {}),
        "carto_basin_by_kind": {k: v for k, v in carto_basin.items() if k != "ALL"},
        "nll_mb_by_kind": parsed["nll_mb_by_kind"],
        "forbid_mass": {
            "wave": SIMPLEX_WAVE_Q,
            "threshold_prob": FORBID_THRESHOLD_PROB,
            "threshold_flow": FORBID_THRESHOLD_FLOW,
            "max_first_flow": max_first_flow,
            "max_first_prob": round(max_first_flow / SIMPLEX_WAVE_Q, 10),
            "cross_domain_max_prob": round(cross_max_flow / SIMPLEX_WAVE_Q, 10),
            "unmatched_closer_max_prob": round(closer_max_flow / SIMPLEX_WAVE_Q, 10),
            "lt_2m16": max_first_flow < FORBID_THRESHOLD_FLOW,
            "rows": forbid_rows,
        },
        "live_lv2_ablate_hit_rows": live_ablate_hit_rows,
        "live_lv2_ablate_total_rows": live_ablate_total_rows,
        "live_lv2_ablate_nll_delta_mb": live_ablate_nll_delta_mb,
    }


# ---------------------------------------------------------------------------
# Automated S_256 Gauge-Equivariance Gate: run(sigma(x)) == sigma(run(x))
# ---------------------------------------------------------------------------

_STRUCT_KEYS: Tuple[str, ...] = (
    "lv0_vertices",
    "lv0_ports",
    "lv0_units",
    "lv1_vertices",
    "lv1_ports",
    "lv1_units",
    "cosets",
    "binder_cuts",
    "binder_settled",
    "codec_sym_bytes",
    "codec_sen_bytes",
    "codec_bin_bytes",
    "pixel_ports",
    "bin_low",
)


def _compare_struct(st_id: Dict, st_sig: Dict) -> Tuple[bool, Dict[str, Tuple[int, int]]]:
    diffs: Dict[str, Tuple[int, int]] = {}
    for k in _STRUCT_KEYS:
        if st_id.get(k) != st_sig.get(k):
            diffs[k] = (int(st_id.get(k, 0)), int(st_sig.get(k, 0)))
    if st_id["shape"]["canon"] != st_sig["shape"]["canon"]:
        diffs["shape.canon"] = (st_id["shape"]["canon"], st_sig["shape"]["canon"])
    return len(diffs) == 0, diffs


def check_s256_equivariance(
    cli: AthenaLabCLI,
    splits: Dict,
    dyck_tr: List,
    code_cases: Dict,
) -> Dict:
    """Deterministic zero-RNG S_256 gauge-equivariance gate verifying run(sigma(x)) == sigma(run(x)).

    Tests three fixed-point-free bijections on all 256 byte values:
      1. sigma_1 (printable ASCII): file hear + status + say reply equivariance + ask NLL equality.
      2. sigma_2 (raw control + high 0x80..0xFF): file hear + status + say reply equivariance.
      3. sigma_full (unrestricted full S_256 derangement incl. NUL/CR/LF/TAB/backslash): file hear + status.
    """
    eq_stream = (
        CBP.render_codec_corpus("c1_infix", splits, repeats=1)[:2048]
        + b"\n\n"
        + CBP.render_codec_corpus("c2_spaced", splits, repeats=1)[:2048]
        + b"\n\n"
        + CBP.render_codec_corpus("c3_call_eq", splits, repeats=1)[:2048]
        + b"\n\n"
        + _build_pure_prose_doc(2048)
    )
    sigma1 = CBP.make_sigma1_printable(eq_stream)
    sigma2 = CBP.make_sigma2_raw(eq_stream)
    sigma_full = CBP.make_sigma_full()

    # Confirm permutations truly destroy ASCII digit order and case bit-shift structure.
    digit_bytes = [ord(str(d)) for d in range(10)]
    s1_digits_mono = all(sigma1[digit_bytes[i]] < sigma1[digit_bytes[i + 1]] for i in range(9))
    s2_digits_mono = all(sigma2[digit_bytes[i]] < sigma2[digit_bytes[i + 1]] for i in range(9))
    sf_digits_mono = all(sigma_full[digit_bytes[i]] < sigma_full[digit_bytes[i + 1]] for i in range(9))
    s1_case_xor = (sigma1[ord("A")] ^ sigma1[ord("a")]) == 0x20
    s2_case_xor = (sigma2[ord("A")] ^ sigma2[ord("a")]) == 0x20
    sf_case_xor = (sigma_full[ord("A")] ^ sigma_full[ord("a")]) == 0x20

    # Build held-out prompts using strictly bytes present in eq_stream.
    alphabet = set(eq_stream)
    raw_queries: List[Tuple[str, bytes, bytes]] = []
    for cd in ("c1_infix", "c2_spaced", "c3_call_eq"):
        for op, a, b in (splits["mod5"][1][:2] + splits["mod10"][1][:2]):
            _, pr_o, ex_o, _ = CBP.format_equation(cd, op, a, b)
            if set(pr_o + ex_o + b"\n").issubset(alphabet):
                raw_queries.append((cd, pr_o, ex_o))
    for i, pr in enumerate(HELDOUT_PROSE_SPLICE_PROMPTS[:4]):
        cont = b"local counts without hidden sign.\n"
        if set(pr + cont).issubset(alphabet):
            raw_queries.append((f"prose{i}", pr, cont.rstrip(b"\n")))
    prompts_id = [p for _, p, _ in raw_queries]
    exps_id = [e for _, _, e in raw_queries]

    def _build_ask_panel(path: str, sigma: Optional[bytes]) -> None:
        with open(path, "w", encoding="utf-8") as f:
            for i, (kind, pr, ex) in enumerate(raw_queries):
                if kind.startswith("prose"):
                    continue
                p_b = CBP.apply_cipher(pr, sigma) if sigma is not None else pr
                e_b = CBP.apply_cipher(ex + b"\n", sigma) if sigma is not None else (ex + b"\n")
                f.write(f"eq:{i}\t{_escape_panel_bytes(p_b)}\t{_escape_panel_bytes(e_b)}\n")

    failures: List[str] = []
    results: Dict[str, Dict] = {}
    with tempfile.TemporaryDirectory(prefix="athena_s256_") as root:
        def _train(tag: str, data: bytes) -> Tuple[str, Dict]:
            fpath = os.path.join(root, f"{tag}.bin")
            sdir = os.path.join(root, f"st_{tag}")
            with open(fpath, "wb") as f:
                f.write(data)
            cli.new(sdir)
            cli.hear(sdir, [fpath])
            return sdir, cli.status(sdir)

        sdir_id, st_id = _train("id", eq_stream)
        reps_id = cli.say_batch_opts(sdir_id, prompts_id, beam=0)
        acc_id = sum(
            int(CBP.score_open_answer(r, e, (b"\n", b" "))[0])
            for r, e, (k, _, _) in zip(reps_id, exps_id, raw_queries)
            if not k.startswith("prose")
        ) / max(1, sum(1 for k, _, _ in raw_queries if not k.startswith("prose")))
        p_id_tsv = os.path.join(root, "eq_id.tsv")
        _build_ask_panel(p_id_tsv, None)
        err_id, _ = cli.ask_gauge(sdir_id, p_id_tsv, ("eq",))
        g_id = _parse_ask_gauge_stderr(err_id)
        nll_id = g_id["nll_mb_by_kind"].get("eq", 0)
        wp_id = g_id["by_kind"].get("eq", {}).get("world_price_q16", 0)

        for name, sigma, do_say, do_ask, io_mode, mono, cxor in (
            ("sigma_1_printable", sigma1, True, True, "file_hear_say_ask_nll", s1_digits_mono, s1_case_xor),
            ("sigma_2_raw_high", sigma2, True, False, "file_hear_plus_say_raw_bytes_no_nul_cr_bs", s2_digits_mono, s2_case_xor),
            ("sigma_full_s256", sigma_full, False, False, "file_hear_status_only (cli say/ask reserve NUL/CR/LF/TAB/backslash)", sf_digits_mono, sf_case_xor),
        ):
            sdir_sg, st_sg = _train(name, CBP.apply_cipher(eq_stream, sigma))
            struct_ok, struct_diffs = _compare_struct(st_id, st_sg)
            entry: Dict[str, object] = {
                "io_mode": io_mode,
                "sigma_sha256": hashlib.sha256(sigma).hexdigest()[:16],
                "digits_monotone_broken": not mono,
                "alpha_case_xor_broken": not cxor,
                "state_bytes_id": st_id["state_bytes"],
                "state_bytes_sigma": st_sg["state_bytes"],
                "state_bytes_delta": st_sg["state_bytes"] - st_id["state_bytes"],
                "struct_equal": struct_ok,
                "struct_diffs": struct_diffs,
            }
            if not struct_ok:
                failures.append(f"{name}:struct_mismatch({','.join(sorted(struct_diffs))})")

            if do_say:
                pr_sg = [CBP.apply_cipher(p, sigma) for p in prompts_id]
                ex_sg = [CBP.apply_cipher(e, sigma) for e in exps_id]
                reps_sg = cli.say_batch_opts(sdir_sg, pr_sg, beam=0)
                equiv_hits = sum(
                    1 for ri, rs in zip(reps_id, reps_sg) if rs == CBP.apply_cipher(ri, sigma)
                )
                equiv_rate = equiv_hits / max(1, len(reps_id))
                nl_sg, sp_sg = CBP.apply_cipher(b"\n", sigma), CBP.apply_cipher(b" ", sigma)
                eq_n = sum(1 for k, _, _ in raw_queries if not k.startswith("prose"))
                acc_sg = sum(
                    int(CBP.score_open_answer(r, e, (nl_sg, sp_sg))[0])
                    for r, e, (k, _, _) in zip(reps_sg, ex_sg, raw_queries)
                    if not k.startswith("prose")
                ) / max(1, eq_n)
                acc_delta = abs(acc_sg - acc_id)
                entry.update({
                    "reply_equiv_rate": round(equiv_rate, 6),
                    "reply_equiv_hits": equiv_hits,
                    "reply_equiv_n": len(reps_id),
                    "ans_acc_id": round(acc_id, 6),
                    "ans_acc_sigma": round(acc_sg, 6),
                    "ans_acc_delta": round(acc_delta, 6),
                })
                if equiv_hits != len(reps_id):
                    failures.append(f"{name}:reply_equiv={equiv_hits}/{len(reps_id)}")
                if acc_delta > 0.0:
                    failures.append(f"{name}:acc_delta={acc_delta:.4f}")

            if do_ask:
                p_sg_tsv = os.path.join(root, f"eq_{name}.tsv")
                _build_ask_panel(p_sg_tsv, sigma)
                err_sg, _ = cli.ask_gauge(sdir_sg, p_sg_tsv, ("eq",))
                g_sg = _parse_ask_gauge_stderr(err_sg)
                nll_sg = g_sg["nll_mb_by_kind"].get("eq", 0)
                wp_sg = g_sg["by_kind"].get("eq", {}).get("world_price_q16", 0)
                entry.update({
                    "nll_mb_id": nll_id,
                    "nll_mb_sigma": nll_sg,
                    "nll_mb_delta": abs(nll_sg - nll_id),
                    "world_price_q16_id": wp_id,
                    "world_price_q16_sigma": wp_sg,
                    "world_price_q16_delta": abs(wp_sg - wp_id),
                })
                if nll_sg != nll_id:
                    failures.append(f"{name}:nll_mb_delta={abs(nll_sg - nll_id)}")
            results[name] = entry

    return {
        "status": "PASS" if not failures else "OPEN",
        "stream_bytes": len(eq_stream),
        "stream_sha256": hashlib.sha256(eq_stream).hexdigest()[:16],
        "n_queries": len(raw_queries),
        "failures": failures,
        "bijections": results,
    }


# ---------------------------------------------------------------------------
# Auxiliary checks: sensory isolation, shuffled foil, ELF-free L0, k-anchor transfer
# ---------------------------------------------------------------------------

def check_sensory_isolation(cli: AthenaLabCLI) -> Dict:
    """Verify pure Track (d) 2x8x8 frames route 100% of pixels to CODEC_SENSORY and wake Rings/Membrane."""
    d_recs = build_track_d_records(12 * 1024)
    blob = b"".join(d_recs)
    with tempfile.TemporaryDirectory(prefix="athena_grok_sen_iso_") as root:
        p = os.path.join(root, "sen.bin")
        sdir = os.path.join(root, "state")
        with open(p, "wb") as f:
            f.write(blob)
        cli.new(sdir)
        cli.hear(sdir, [p])
        st = cli.status(sdir)
    return {
        "bytes": len(blob),
        "frames": len(d_recs),
        "pixel_ports": st["pixel_ports"],
        "bin_low": st["bin_low"],
        "codec_sym_bytes": st["codec_sym_bytes"],
        "codec_sen_bytes": st["codec_sen_bytes"],
        "codec_bin_bytes": st["codec_bin_bytes"],
        "rings_frames": st["rings_frames"],
        "rings_figures": st["rings_figures"],
        "rings_places": st["rings_places"],
        "turns_compared": st["turns_compared"],
        "turns_names": st["turns_names"],
        "membrane_present": st["membrane_present"],
        "membrane_chart": st["membrane_chart"],
        "membrane_protos": st["membrane_protos"],
        "membrane_words": st["membrane_words"],
        "membrane_episodes": st["membrane_episodes"],
    }


def check_mixed_no_elf(cli: AthenaLabCLI, n_bytes: int, splits: Dict, dyck_tr: List, code_cases: Dict) -> Dict:
    """Verify zero Track (d) pixel leakage into L0 when Track (c) ELF binary bytes are omitted."""
    raw, meta = build_mixed_stream(n_bytes, splits, dyck_tr, code_cases, b"")
    meta.pop("sigma1", None)
    with tempfile.TemporaryDirectory(prefix="athena_grok_noelf_") as root:
        p = os.path.join(root, "mix_noelf.bin")
        sdir = os.path.join(root, "state")
        with open(p, "wb") as f:
            f.write(raw)
        cli.new(sdir)
        cli.hear(sdir, [p])
        st = cli.status(sdir)
    return {
        "n_bytes": n_bytes,
        "pixel_ports": st["pixel_ports"],
        "bin_low": st["bin_low"],
        "codec_sym_bytes": st["codec_sym_bytes"],
        "codec_sen_bytes": st["codec_sen_bytes"],
        "codec_bin_bytes": st["codec_bin_bytes"],
        "rings_frames": st["rings_frames"],
        "membrane_episodes": st["membrane_episodes"],
    }


def check_long_record(cli: AthenaLabCLI) -> Dict:
    """Verify >1024-symbol symbolic and sensory-paired label records survive without truncation."""
    long_tok = (b"longlbl_" * 140) + b"end"
    assert len(long_tok) > 1024
    warmup = b"".join(build_track_d_records(12288))
    frame = make_sensory_64("quad", 0)
    sen_rec = b"Q" + frame + frame + b"Q\n" + long_tok + b"\n"
    sym_rec = (b"alpha beta gamma delta " * 52) + b"tail_marker_z=99\n"
    assert len(sym_rec) > 1024
    blob = warmup + (sen_rec * 2) + (sym_rec * 4)
    with tempfile.TemporaryDirectory(prefix="athena_grok_long_") as root:
        p = os.path.join(root, "long.bin")
        sdir = os.path.join(root, "state")
        with open(p, "wb") as f:
            f.write(blob)
        cli.new(sdir)
        cli.hear(sdir, [p])
        st = cli.status(sdir)
        data = open(os.path.join(sdir, "state"), "rb").read()
        mi = data.find(b"membran4\x00")
        ci = data.find(b"coset3\x00")
        mem_verbatim = mi != -1 and ci != -1 and (long_tok in data[mi:ci])
        rep = cli.say_batch_opts(sdir, [b"tail_marker_z="], beam=0)[0]
        tail_hit, _ = CBP.score_open_answer(rep, b"99", (b"\n", b" "))
    return {
        "long_rec_ok": bool(st["heard_octets"] == len(blob) and mem_verbatim and tail_hit),
        "long_tok_bytes": len(long_tok),
        "sym_rec_bytes": len(sym_rec),
        "mem_verbatim": bool(mem_verbatim),
        "tail_hit": bool(tail_hit),
        "heard_octets": st["heard_octets"],
        "expected_octets": len(blob),
    }


def check_checkpoint_roundtrip(
    cli: AthenaLabCLI,
    n_bytes: int,
    splits: Dict,
    dyck_tr: List,
    code_cases: Dict,
    elf_blob: bytes,
) -> Dict:
    """Verify portable save/reload round-trip fidelity across membran4 + coset3 + split hear."""
    raw, meta = build_mixed_stream(n_bytes, splits, dyck_tr, code_cases, elf_blob, regime="contiguous")
    meta.pop("sigma1", None)
    cut = len(raw) // 2
    while cut < len(raw) and raw[cut : cut + 1] != b"\n":
        cut += 1
    if cut < len(raw):
        cut += 1
    prompts = [p for p, _ in HELDOUT_GENERATION_PROMPTS] + [p for p, _, _ in build_track_d_eval()[:4]]
    with tempfile.TemporaryDirectory(prefix="athena_grok_rt_") as root:
        f1 = os.path.join(root, "p1.bin")
        f2 = os.path.join(root, "p2.bin")
        sd = os.path.join(root, "st")
        sd2 = os.path.join(root, "st_copy")
        with open(f1, "wb") as f:
            f.write(raw[:cut])
        with open(f2, "wb") as f:
            f.write(raw[cut:])
        cli.new(sd)
        cli.hear(sd, [f1])
        st_mid = cli.status(sd)
        cli.hear(sd, [f2])
        st_a = cli.status(sd)
        reps_a = cli.say_batch_opts(sd, prompts, beam=0)
        shutil.copytree(sd, sd2)
        st_b = cli.status(sd2)
        reps_b = cli.say_batch_opts(sd2, prompts, beam=0)
        raw_state = open(os.path.join(sd, "state"), "rb").read()
        has_tags = (b"membran4\x00" in raw_state) and (b"coset3\x00" in raw_state)
    st_eq = (
        st_a["lv0_vertices"] == st_b["lv0_vertices"]
        and st_a["cosets"] == st_b["cosets"]
        and st_a["cosets_obs"]["mknn_pm"] == st_b["cosets_obs"]["mknn_pm"]
        and st_a["cosets_obs"]["cknna_pm"] == st_b["cosets_obs"]["cknna_pm"]
        and st_a["membrane_words"] == st_b["membrane_words"]
        and st_a["membrane_protos"] == st_b["membrane_protos"]
        and st_a["membrane_episodes"] == st_b["membrane_episodes"]
    )
    rep_eq = reps_a == reps_b
    return {
        "roundtrip_ok": bool(has_tags and st_eq and rep_eq and st_mid["heard_octets"] == cut and st_a["heard_octets"] == len(raw)),
        "has_tags": bool(has_tags),
        "status_equal": bool(st_eq),
        "replies_equal": bool(rep_eq),
        "cosets": st_a["cosets"],
        "membrane_episodes": st_a["membrane_episodes"],
        "cknna_pm": st_a["cosets_obs"]["cknna_pm"],
    }


def check_shuffled_label_foil(
    cli: AthenaLabCLI,
    n_bytes: int,
    splits: Dict,
    dyck_tr: List,
    code_cases: Dict,
    elf_blob: bytes,
) -> Dict:
    """Train identical mixed stream with cyclically deranged Track (d) labels as cross-modal foil."""
    raw, meta = build_mixed_stream(n_bytes, splits, dyck_tr, code_cases, elf_blob, shuffle_d_labels=True)
    meta.pop("sigma1", None)
    sensory_tests = build_track_d_eval()
    with tempfile.TemporaryDirectory(prefix="athena_grok_shuf_") as root:
        p = os.path.join(root, "mix_shuf.bin")
        sdir = os.path.join(root, "state")
        with open(p, "wb") as f:
            f.write(raw)
        cli.new(sdir)
        cli.hear(sdir, [p])
        st = cli.status(sdir)
        reps = cli.say_batch(sdir, [pr for pr, _, _ in sensory_tests])
    shuf_acc = sum(
        int(CBP.score_open_answer(r, ex, (b"\n", b" "))[0])
        for r, (_, ex, _) in zip(reps, sensory_tests)
    ) / max(1, len(sensory_tests))
    return {
        "n_bytes": n_bytes,
        "rings_frames": st["rings_frames"],
        "membrane_episodes": st["membrane_episodes"],
        "mknn_pm": st["cosets_obs"]["mknn_pm"],
        "cknna_pm": st["cosets_obs"]["cknna_pm"],
        "sensory_true_acc": round(shuf_acc, 6),
    }


def run_transfer_probe(cli: AthenaLabCLI, splits: Dict, dyck_tr: List, code_cases: Dict) -> Dict:
    """Hold-one-codec-out zero-shot k-anchor transfer (k in {2, 4, 8}) from c1/c3 -> c4/c5/c6/cipher."""
    joint_plain = CBP.build_joint_plain_stream(splits, dyck_tr, code_cases)
    sigma1 = CBP.make_sigma1_printable(joint_plain)
    base_data = (
        CBP.render_codec_corpus("c1_infix", splits, repeats=2)
        + CBP.render_codec_corpus("c3_call_eq", splits, repeats=1)
    )
    anchor_pool = [q for q in splits["mod10"][0] if q[0] == "add"][:16] + [
        q for q in splits["mod10"][0] if q[0] == "sub"
    ][:16]
    anchor_pool = CBP.coprime_order(anchor_pool, 7)
    targets = [
        ("c4_call_arrow", None),
        ("c5_call_nl", None),
        ("c6_postfix", None),
        ("cipher_s1_c1", sigma1),
    ]
    by_k: Dict[int, List[float]] = {2: [], 4: [], 8: []}
    detail: Dict[str, Dict[str, float]] = {}
    with tempfile.TemporaryDirectory(prefix="athena_grok_xfer_") as root:
        base_dir = os.path.join(root, "base")
        base_path = os.path.join(root, "base.txt")
        with open(base_path, "wb") as f:
            f.write(base_data)
        cli.new(base_dir)
        cli.hear(base_dir, [base_path])
        base_st = cli.status(base_dir)
        for tname, t_sig in targets:
            t_codec = "c1_infix" if tname == "cipher_s1_c1" else tname
            detail[tname] = {}
            for k in (2, 4, 8):
                anchors = anchor_pool[:k]
                anchor_set = set(anchors)
                test_q = [q for q in splits["mod10"][1] if q not in anchor_set]
                anc_bytes = b"".join(CBP.format_equation(t_codec, op, a, b)[0] for op, a, b in anchors)
                if t_sig is not None:
                    anc_bytes = CBP.apply_cipher(anc_bytes, t_sig)
                kdir = os.path.join(root, f"{tname}_k{k}")
                shutil.copytree(base_dir, kdir)
                anc_file = os.path.join(root, f"{tname}_k{k}.txt")
                with open(anc_file, "wb") as f:
                    f.write(anc_bytes)
                cli.hear(kdir, [anc_file])
                ev = CBP.eval_codec_queries(cli, kdir, t_codec, test_q, sigma=t_sig)
                by_k[k].append(ev["acc"])
                detail[tname][f"k{k}"] = round(ev["acc"], 6)
    return {
        "mean_by_k": {f"k{k}": round(sum(v) / max(1, len(v)), 6) for k, v in by_k.items()},
        "targets": detail,
        "base_shape": base_st["shape"],
    }


# ---------------------------------------------------------------------------
# Per-rung evaluator
# ---------------------------------------------------------------------------

def _summarize_constit(geom: Dict) -> List[Dict[str, int]]:
    rows = geom.get("GEOM_CONSTIT", [])
    if isinstance(rows, dict):
        rows = [rows]
    out = []
    for row in rows:
        out.append({k: _to_int(v) for k, v in row.items()})
    out.sort(key=lambda r: r.get("lv", 0))
    return out


def _extract_v4d_geom(geom: Dict) -> Dict:
    out: Dict[str, object] = {}
    for prefix in ("GEOM_SMITH", "GEOM_HODGE_ENERGY", "GEOM_SYMP", "GEOM_ANALYTIC_RES", "GEOM_HODGE_SPARSE"):
        matches = {k: v for k, v in geom.items() if k == prefix or k.startswith(prefix + "_")}
        if matches:
            out[prefix] = matches
    for key in ("GEOM_BASIN", "CARTO_BASIN", "GEOM_INFO_CHEM", "GEOM_PLATONIC"):
        if key in geom:
            out[key] = geom[key]
    return out


def _extract_spectral_gap(geom: Dict) -> Optional[int]:
    """Extract discrete Fiedler / spectral gap proxy from GEOM_PLATONIC or v4.D microscope."""
    plat = geom.get("GEOM_PLATONIC")
    if isinstance(plat, dict) and "fiedler_l2_q16" in plat:
        return _to_int(plat["fiedler_l2_q16"])
    for key in ("GEOM_HODGE_SPARSE_COSET", "GEOM_HODGE_COSET", "GEOM_HODGE_MACRO"):
        row = geom.get(key)
        if isinstance(row, dict):
            for fld in ("lambda2_m", "fiedler_m", "gap_m", "spectral_gap_m"):
                if fld in row:
                    return _to_int(row[fld])
    basins = geom.get("GEOM_BASIN") or geom.get("CARTO_BASIN")
    if isinstance(basins, list):
        for row in basins:
            for fld in ("lambda2_m", "fiedler_m", "gap_m"):
                if fld in row:
                    return _to_int(row[fld])
    return None


def _run_ablation_probe(
    cli: AthenaLabCLI,
    sdir: str,
    ablation_flags: Sequence[str],
    codec_prompts: Sequence[bytes],
    codec_exps: Sequence[bytes],
    role_prompts: Sequence[bytes],
    role_exps: Sequence[bytes],
    gen_prompts: Sequence[Tuple[bytes, bytes]],
    base_codec_replies: Sequence[bytes],
    base_role_replies: Sequence[bytes],
    base_beam4_replies: Sequence[bytes],
    base_codec_acc: float,
    base_role_mean: float,
    base_beam4_q: Dict,
) -> Dict[str, Dict]:
    """Evaluate causal deltas for each supported runtime ablation flag."""
    results: Dict[str, Dict] = {}
    if not ablation_flags:
        return results
    g_prs = [p for p, _ in gen_prompts]
    probe_prompts = list(codec_prompts) + list(role_prompts)
    n_c = len(codec_prompts)
    for flag in ablation_flags:
        ab_reps = cli.say_batch_opts(sdir, probe_prompts, beam=cli.beam, extra_flags=(flag,))
        ab_c = ab_reps[:n_c]
        ab_r = ab_reps[n_c:]
        ab_codec_acc = sum(
            int(CBP.score_open_answer(r, e, (b"\n", b" "))[0]) for r, e in zip(ab_c, codec_exps)
        ) / max(1, len(codec_exps))
        ab_role_mean = sum(
            int(CBP.score_open_answer(r, e, (b"\n", b" ", b"."))[0]) for r, e in zip(ab_r, role_exps)
        ) / max(1, len(role_exps))
        c_diff = sum(1 for a, b in zip(ab_c, base_codec_replies) if a != b)
        r_diff = sum(1 for a, b in zip(ab_r, base_role_replies) if a != b)
        tot_diff_pm = ((c_diff + r_diff) * 1000) // max(1, len(ab_c) + len(ab_r))
        entry: Dict[str, object] = {
            "codec_acc_delta": round(base_codec_acc - ab_codec_acc, 6),
            "role_acc_delta": round(base_role_mean - ab_role_mean, 6),
            "reply_diff_pm": tot_diff_pm,
        }
        if flag in ("no-lv2", "no-scope", "no-slots", "no-phase", "no-turn-damp", "no-smith-j"):
            ab_b4 = cli.say_batch_opts(sdir, g_prs, beam=4, extra_flags=(flag,))
            ab_b4_q = score_generation_quality(gen_prompts, ab_b4)
            b4_diff = sum(1 for a, b in zip(ab_b4, base_beam4_replies) if a != b)
            entry["beam4_lock4_pm"] = ab_b4_q["lock4_pm"]
            entry["beam4_lock4_delta_pm"] = round(ab_b4_q["lock4_pm"] - base_beam4_q["lock4_pm"], 1)
            entry["beam4_amnesia_delta_pm"] = ab_b4_q["amnesia_pm"] - base_beam4_q["amnesia_pm"]
            entry["beam4_diff_pm"] = (b4_diff * 1000) // max(1, len(ab_b4))
        results[flag] = entry
    return results


def eval_rung(
    cli: AthenaLabCLI,
    size_label: str,
    n_bytes: int,
    splits: Dict,
    dyck_tr: List,
    code_cases: Dict,
    elf_blob: bytes,
    ablation_mode: str,
    regime: str = "contiguous",
) -> Dict:
    t0 = time.monotonic()
    stream, meta = build_mixed_stream(n_bytes, splits, dyck_tr, code_cases, elf_blob, regime=regime)
    sigma1 = meta.pop("sigma1")
    chiral_tests, role_tests = build_track_b_eval()
    sensory_tests = build_track_d_eval()

    with tempfile.TemporaryDirectory(prefix=f"athena_grok_{regime}_{size_label}_") as root:
        data_path = os.path.join(root, f"mix_{regime}_{size_label}.bin")
        sdir = os.path.join(root, "state")
        role_persist_path = os.path.join(root, "persist_role.tsv")
        var_persist_path = os.path.join(root, "persist_var.tsv")
        filler64 = " ".join(NEUTRAL_FILLERS) + " " + " ".join(NEUTRAL_FILLERS)
        with open(data_path, "wb") as f:
            f.write(stream)
        with open(role_persist_path, "w", encoding="utf-8") as f:
            f.write(f"Mara gave the key to Veda. \tVeda gave the key to Mara. \t{filler64}\n")
        with open(var_persist_path, "w", encoding="utf-8") as f:
            f.write(f"r0=2 r1=5 | S3M r2 r0 r1; \tS3M r2 r1 r0; \t{filler64}\n")

        cli.new(sdir)
        cli.hear(sdir, [data_path])
        st = cli.status(sdir)
        geom_role = cli.geom(sdir, f"grok_{size_label}_role", role_persist_path)
        geom_var = cli.geom(sdir, f"grok_{size_label}_var", var_persist_path)

        # 1) All-7-codec evaluation covering mod5, mod10, s3, d4, carry
        q_items = (
            splits["mod5"][1][:2]
            + splits["mod10"][1][:2]
            + splits["s3"][1][:2]
            + splits["d4"][1][:2]
            + splits["carry"][1][:2]
        )
        pr_c, ex_c = [], []
        for cd in CBP.CODEC_NAMES:
            for op, a, b in q_items[:4]:
                _, po, eo, _ = CBP.format_equation(cd, op, a, b)
                pr_c.append(po)
                ex_c.append(eo)
        # Dedicated non-abelian S3/D4 codec probes (c1 & c3)
        for cd in ("c1_infix", "c3_call_eq"):
            for op, a, b in splits["s3"][1][:2] + splits["d4"][1][:2]:
                _, po, eo, _ = CBP.format_equation(cd, op, a, b)
                pr_c.append(po)
                ex_c.append(eo)

        # Exact c2_spaced 50-query held-out panel (mod5: 10q + mod10: 40q)
        c2_50q_items = splits["mod5"][1] + splits["mod10"][1]
        pr_c2_50, ex_c2_50 = [], []
        for op, a, b in c2_50q_items:
            _, po, eo, _ = CBP.format_equation("c2_spaced", op, a, b)
            pr_c2_50.append(po)
            ex_c2_50.append(eo)

        pr_s1 = [CBP.apply_cipher(p, sigma1) for p in pr_c[:8]]
        ex_s1 = [CBP.apply_cipher(e, sigma1) for e in ex_c[:8]]
        nl_s1, sp_s1 = CBP.apply_cipher(b"\n", sigma1), CBP.apply_cipher(b" ", sigma1)

        # cut_SR open vs pre-trigger
        pr_cut_o, ex_cut_o, pr_cut_p, opts_cut_p = [], [], [], []
        for op, a, b in splits["mod10"][1][:6]:
            _, po, eo, opts = CBP.format_equation("c1_infix", op, a, b)
            pr_cut_o.append(po)
            ex_cut_o.append(eo)
            pr_cut_p.append(f"{a}{CBP.op_infix_sym(op)}{b}".encode("ascii"))
            opts_cut_p.append(opts)

        # Non-abelian register swap pairs
        swaps = code_cases["trace_swap_pairs"][:6]
        pr_sw = []
        for pf, _, pr, _, _ in swaps:
            pr_sw.extend((pf, pr))

        # Chiral 3-cycle probes
        pr_ch = [p for p, _, _ in chiral_tests]
        ex_ch = [e for _, e, _ in chiral_tests]

        # Role-swap persistence probes across t in {1,3,7,15,31,63}
        pr_rl, ex_rl, rl_lags = [], [], []
        for lag in PERSIST_LAGS:
            for p, e in role_tests[lag]:
                pr_rl.append(p)
                ex_rl.append(e)
                rl_lags.append(lag)

        # Sensory label & foil probes
        pr_sn = [p for p, _, _ in sensory_tests]
        ex_sn = [e for _, e, _ in sensory_tests]
        fl_sn = [fl for _, _, fl in sensory_tests]

        # Held-out prose/code prompts for greedy say quality
        gen_prs = [p for p, _ in HELDOUT_GENERATION_PROMPTS]

        all_prompts = pr_c + pr_c2_50 + pr_s1 + pr_cut_o + pr_cut_p + pr_sw + pr_ch + pr_rl + pr_sn + gen_prs
        all_reps = cli.say_batch(sdir, all_prompts)

        off = 0
        rc = all_reps[off : off + len(pr_c)]; off += len(pr_c)
        rc2_50 = all_reps[off : off + len(pr_c2_50)]; off += len(pr_c2_50)
        rs1 = all_reps[off : off + len(pr_s1)]; off += len(pr_s1)
        rco = all_reps[off : off + len(pr_cut_o)]; off += len(pr_cut_o)
        rcp = all_reps[off : off + len(pr_cut_p)]; off += len(pr_cut_p)
        rsw = all_reps[off : off + len(pr_sw)]; off += len(pr_sw)
        rch = all_reps[off : off + len(pr_ch)]; off += len(pr_ch)
        rrl = all_reps[off : off + len(pr_rl)]; off += len(pr_rl)
        rsn = all_reps[off : off + len(pr_sn)]; off += len(pr_sn)
        rgn = all_reps[off : off + len(gen_prs)]

        # Beam=4 held-out generation quality probe (lock4 + amnesia)
        b4_reps = cli.say_batch_opts(sdir, gen_prs, beam=4)
        greedy_q = score_generation_quality(HELDOUT_GENERATION_PROMPTS, rgn)
        beam4_q = score_generation_quality(HELDOUT_GENERATION_PROMPTS, b4_reps)

        # 30-step raw beta=1 cross-domain splice rate on held-out pure prose prompts
        splice_30 = measure_splice_rate_30(cli, sdir)

        codec_acc = sum(int(CBP.score_open_answer(r, e, (b"\n", b" "))[0]) for r, e in zip(rc, ex_c)) / max(1, len(ex_c))
        c2_50_hits = sum(int(CBP.score_open_answer(r, e, (b"\n", b" "))[0]) for r, e in zip(rc2_50, ex_c2_50))
        c2_50_acc = c2_50_hits / max(1, len(ex_c2_50))
        s1_acc = sum(int(CBP.score_open_answer(r, e, (nl_s1, sp_s1))[0]) for r, e in zip(rs1, ex_s1)) / max(1, len(ex_s1))
        plain_subset_acc = sum(int(CBP.score_open_answer(r, e, (b"\n", b" "))[0]) for r, e in zip(rc[:8], ex_c[:8])) / 8.0
        cipher_ratio = 0.0 if plain_subset_acc == 0.0 else (s1_acc / plain_subset_acc)

        cut_o_hits = sum(int(CBP.score_open_answer(r, e, (b"\n", b" "))[0]) for r, e in zip(rco, ex_cut_o))
        cut_p_hits = 0
        for r, opts in zip(rcp, opts_cut_p):
            ln = r.split(b"\n", 1)[0]
            if any(ln == opt or r.startswith(opt + b"\n") or r.startswith(opt + b" ") for opt in opts):
                cut_p_hits += 1
        cut_clean = (cut_o_hits + cut_p_hits) / max(1, len(ex_cut_o) + len(opts_cut_p))

        swap_hits = 0
        for i, (_, ef, _, er, _) in enumerate(swaps):
            hf, _ = CBP.score_open_answer(rsw[2 * i], ef, (b"\n", b" "))
            hr, _ = CBP.score_open_answer(rsw[2 * i + 1], er, (b"\n", b" "))
            swap_hits += int(hf and hr)
        swap_acc = swap_hits / max(1, len(swaps))

        chiral_hits = sum(int(CBP.score_open_answer(r, e, (b"\n", b" ", b"."))[0]) for r, e in zip(rch, ex_ch))
        chiral_acc = chiral_hits / max(1, len(ex_ch))

        role_by_lag: Dict[int, List[int]] = {lag: [] for lag in PERSIST_LAGS}
        role_all_hits: List[int] = []
        for r, e, lag in zip(rrl, ex_rl, rl_lags):
            h = int(CBP.score_open_answer(r, e, (b"\n", b" ", b"."))[0])
            role_by_lag[lag].append(h)
            role_all_hits.append(h)
        role_acc_by_lag = {f"t{lag}": round(sum(v) / max(1, len(v)), 6) for lag, v in role_by_lag.items()}
        role_mean_acc = sum(role_all_hits) / max(1, len(role_all_hits))
        max_persist_lag = max((lag for lag, v in role_by_lag.items() if (sum(v) / max(1, len(v))) >= 0.5), default=0)

        sn_true = sum(int(CBP.score_open_answer(r, e, (b"\n", b" "))[0]) for r, e in zip(rsn, ex_sn)) / max(1, len(ex_sn))
        sn_foil = sum(int(CBP.score_open_answer(r, fl, (b"\n", b" "))[0]) for r, fl in zip(rsn, fl_sn)) / max(1, len(fl_sn))

        # Runtime causal ablation probes (auto-detected or explicitly listed)
        if ablation_mode == "none":
            ab_flags: List[str] = []
        elif ablation_mode == "auto":
            ab_flags = cli.detect_ablations(sdir, CANDIDATE_ABLATIONS)
        else:
            req = [tok.strip() for tok in ablation_mode.split(",") if tok.strip()]
            ab_flags = cli.detect_ablations(sdir, req)
        ablation_results = _run_ablation_probe(
            cli, sdir, ab_flags,
            pr_c, ex_c, pr_rl, ex_rl, HELDOUT_GENERATION_PROMPTS,
            rc, rrl, b4_reps,
            codec_acc, role_mean_acc, beam4_q,
        )

        # Live rollout telemetry capture via `athena ask ... carto=` (G8, forbidden mass, L2 ablate_hit)
        live_rollout = capture_live_rollout_panel(cli, sdir, root, splits, ab_flags)
        live_rollout["splice_30"] = splice_30

    state_ratio = st["state_bytes"] / max(1, n_bytes)
    port_sep_ok = (
        st["pixel_ports"] == 0
        and st["codec_sym_bytes"] > 0
        and st["codec_sen_bytes"] > 0
        and st["codec_bin_bytes"] > 0
    )

    gp_role = _parse_geom_persist(geom_role)
    gp_var = _parse_geom_persist(geom_var)
    constit = _summarize_constit(geom_role)
    elapsed_s = round(time.monotonic() - t0, 3)

    # Preserve persisted status `phase:` separately before folding live geom/CARTO_BASIN telemetry.
    status_phase = dict(st["phase"])
    cb_live = live_rollout.get("carto_basin_all", {})
    # Fold live GEOM_INFO_CHEM, CARTO_BASIN (from `geom` and `athena ask carto=`), GEOM_SMITH, and GEOM_SYMP.
    ic_rows = geom_role.get("GEOM_INFO_CHEM") or []
    ic_row = ic_rows[-1] if isinstance(ic_rows, list) and ic_rows else (ic_rows if isinstance(ic_rows, dict) else {})
    cb_rows = geom_role.get("CARTO_BASIN") or []
    cb_row = cb_rows[-1] if isinstance(cb_rows, list) and cb_rows else (cb_rows if isinstance(cb_rows, dict) else {})
    if ic_row or cb_row or cb_live:
        st["phase_line_present"] = True
        ph_m = st["phase"]
        ph_m["millman_dep"] = max(
            ph_m["millman_dep"],
            _to_int(ic_row.get("mm_dep")),
            _to_int(cb_row.get("millman_deposits")),
            _to_int(cb_live.get("millman_deposits")),
        )
        ph_m["millman_heat"] = max(
            ph_m["millman_heat"],
            _to_int(ic_row.get("mm_heat_q16")),
            _to_int(cb_row.get("millman_heat_mb2")),
            _to_int(cb_live.get("millman_heat_mb2")),
        )
        ph_m["cancel"] = max(
            ph_m["cancel"],
            _to_int(ic_row.get("canc")),
            _to_int(cb_row.get("interf_cancel_pm")),
            _to_int(cb_live.get("interf_cancel_pm")),
            _to_int(cb_live.get("beam_escape_ok")),
        )
        ph_m["interf_cancel_pm"] = max(
            _to_int(cb_row.get("interf_cancel_pm")),
            _to_int(cb_live.get("interf_cancel_pm")),
        )
        ph_m["beam_escape_ok"] = max(
            _to_int(cb_row.get("beam_escape_ok")),
            _to_int(cb_live.get("beam_escape_ok")),
        )
        ph_m["turn_gamma"] = max(
            ph_m["turn_gamma"],
            _to_int(ic_row.get("gamma_q16")),
            _to_int(cb_row.get("turn_gamma_pm")),
            _to_int(cb_live.get("turn_gamma_pm")),
        )
    if live_rollout.get("live_lv2_ablate_hit_rows") is not None:
        st["quot"]["ablate_hit"] = max(st["quot"]["ablate_hit"], int(live_rollout["live_lv2_ablate_hit_rows"]))
    gs_row = geom_role.get("GEOM_SMITH") or {}
    sy_row = geom_role.get("GEOM_SYMP") or {}
    if isinstance(gs_row, dict) and gs_row:
        st["smith_line_present"] = True
        st["smith"]["tpow"] = max(st["smith"]["tpow"], _to_int(gs_row.get("tpow_pm")))
        st["smith"]["halt_dist"] = max(st["smith"]["halt_dist"], _to_int(gs_row.get("halt_dist_q16")))
    if isinstance(sy_row, dict) and sy_row:
        st["smith"]["lift_ret"] = max(st["smith"]["lift_ret"], _to_int(sy_row.get("lift_ret")))

    criteria = {
        "c1_codec_ood_acc": round(codec_acc, 6),
        "c2_cipher_invariance": round(cipher_ratio, 6),
        "c3_cut_sr_clean": round(cut_clean, 6),
        "c4_non_abelian_order": round(0.5 * (swap_acc + chiral_acc), 6),
        "c5_role_persist_t63": role_acc_by_lag["t63"],
        "c5_role_persist_t255": role_acc_by_lag["t255"],
        "c6_state_bytes_ratio": round(state_ratio, 6),
        "c7_portcodec_separation": port_sep_ok,
        "c8_sensory_foil_gap": round(sn_true - sn_foil, 6),
        "c9_geom_cosets_and_laws": st["cosets"] + st["shape"]["canon"] + st["shape"]["hits"],
    }

    v4_obs = {
        "shape": st["shape"],
        "cosets": st["cosets_obs"],
        "relframe": st["relframe"],
        "scope": st["scope"],
        "quot": st["quot"],
        "phase_present": st["phase_line_present"],
        "phase": st["phase"],
        "status_phase": status_phase,
        "live_rollout": live_rollout,
        "smith_present": st["smith_line_present"],
        "smith": st["smith"],
        "rings": {
            "frames": st["rings_frames"],
            "figures": st["rings_figures"],
            "count": st["rings_count"],
            "above": st["rings_above"],
            "places": st["rings_places"],
            "turns_compared": st["turns_compared"],
            "turns_names": st["turns_names"],
            "turns_blind": st["turns_blind"],
        },
        "membrane": {
            "present": st["membrane_present"],
            "chart": st["membrane_chart"],
            "protos": st["membrane_protos"],
            "words": st["membrane_words"],
            "lex": st["membrane_lex"],
            "episodes": st["membrane_episodes"],
            "seq_v": st["membrane_seq_v"],
        },
        "geom_lock": geom_role.get("GEOM_LOCK", {}),
        "geom_hodge_macro": geom_role.get("GEOM_HODGE_MACRO", {}),
        "geom_hodge_coset": geom_role.get("GEOM_HODGE_COSET", {}),
        "geom_constit": constit,
        "geom_contour": geom_role.get("GEOM_CONTOUR", {}),
        "geom_persist_role": gp_role,
        "geom_persist_var": gp_var,
        "spectral_gap_m": _extract_spectral_gap(geom_role),
        "v4d_geom": _extract_v4d_geom(geom_role),
    }

    return {
        "size_label": size_label,
        "regime": regime,
        "elapsed_s": elapsed_s,
        "stream": meta,
        "status": {
            "state_bytes": st["state_bytes"],
            "format": st["format"],
            "levels": st["levels"],
            "lv0_vertices": st["lv0_vertices"],
            "lv0_ports": st["lv0_ports"],
            "lv0_units": st["lv0_units"],
            "pixel_ports": st["pixel_ports"],
            "bin_low": st["bin_low"],
            "lv1_vertices": st["lv1_vertices"],
            "lv2_vertices": st["lv2_vertices"],
            "lv3_vertices": st["lv3_vertices"],
            "cosets": st["cosets"],
            "coset_strata": st["coset_strata"],
            "joint_frames": st["joint_frames"],
            "joint_laws_alu": st["joint_laws_alu"],
            "joint_laws_perm": st["joint_laws_perm"],
            "codec_sym_bytes": st["codec_sym_bytes"],
            "codec_sen_bytes": st["codec_sen_bytes"],
            "codec_bin_bytes": st["codec_bin_bytes"],
            "rings_frames": st["rings_frames"],
            "binder_cuts": st["binder_cuts"],
            "binder_settled": st["binder_settled"],
            "l2_closed": st["l2_closed"],
            "l3_closed": st["l3_closed"],
            "shape_line_present": st["shape_line_present"],
            "shape_id": st["shape_id"],
        },
        "detail": {
            "codec_plain_acc": round(codec_acc, 6),
            "c2_spaced_50q_acc": round(c2_50_acc, 6),
            "c2_spaced_50q_hits": c2_50_hits,
            "c2_spaced_50q_n": len(ex_c2_50),
            "c2_spaced_leak_count": meta["c2_spaced_leak_count"],
            "cipher_s1_acc": round(s1_acc, 6),
            "splice_rate_30": splice_30["splice_rate_30"],
            "splice_same_line_rate_30": splice_30["same_line_splice_rate_30"],
            "splice_post_nl_rate_30": splice_30["post_nl_splice_rate_30"],
            "forbid_max_first_prob": live_rollout["forbid_mass"]["max_first_prob"],
            "forbid_lt_2m16": live_rollout["forbid_mass"]["lt_2m16"],
            "cut_open_acc": round(cut_o_hits / max(1, len(ex_cut_o)), 6),
            "cut_pre_acc": round(cut_p_hits / max(1, len(opts_cut_p)), 6),
            "trace_swap_acc": round(swap_acc, 6),
            "chiral_3cycle_acc": round(chiral_acc, 6),
            "role_persist_by_lag": role_acc_by_lag,
            "role_persist_mean": round(role_mean_acc, 6),
            "max_persist_lag_ge_50pct": max_persist_lag,
            "sensory_true_acc": round(sn_true, 6),
            "sensory_foil_acc": round(sn_foil, 6),
            "vertices_per_kib": round(st["lv0_vertices"] / max(1e-9, n_bytes / 1024.0), 4),
            "geom_persist": gp_role,
            "geom_persist_var": gp_var,
            "geom_adelic": geom_role.get("GEOM_ADELIC", {}),
            "geom_contour": geom_role.get("GEOM_CONTOUR", {}),
        },
        "beam4_quality": {
            "greedy": greedy_q,
            "beam4": beam4_q,
        },
        "ablations": ablation_results,
        "v4_observables": v4_obs,
        "criteria": criteria,
    }


# ---------------------------------------------------------------------------
# Phase transitions & Complete 9-Gate Evaluation
# ---------------------------------------------------------------------------

def compute_phase_transitions(rungs: Sequence[Dict]) -> Dict[str, Optional[str]]:
    """Smallest N label crossing each legacy criterion threshold (None if unreached)."""
    thresholds: Dict[str, Callable[[Dict], bool]] = {
        "c1_codec_ood_acc": lambda r: r["criteria"]["c1_codec_ood_acc"] >= 0.80,
        "c2_cipher_invariance": lambda r: r["criteria"]["c2_cipher_invariance"] >= 0.80 and r["detail"]["cipher_s1_acc"] >= 0.50,
        "c3_cut_sr_clean": lambda r: r["criteria"]["c3_cut_sr_clean"] >= 0.80,
        "c4_non_abelian_order": lambda r: r["criteria"]["c4_non_abelian_order"] >= 0.80,
        "c5_role_persist_t63": lambda r: r["criteria"]["c5_role_persist_t63"] >= 0.75,
        "c6_state_bytes_ratio": lambda r: r["criteria"]["c6_state_bytes_ratio"] <= 1.00,
        "c7_portcodec_separation": lambda r: bool(r["criteria"]["c7_portcodec_separation"]),
        "c8_sensory_foil_gap": lambda r: r["criteria"]["c8_sensory_foil_gap"] >= 0.50,
        "c9_geom_cosets_and_laws": lambda r: r["criteria"]["c9_geom_cosets_and_laws"] > 0,
    }
    return {k: next((r["size_label"] for r in rungs if pred(r)), None) for k, pred in thresholds.items()}


def evaluate_9_gates(
    rungs: Sequence[Dict],
    sen_iso: Dict,
    no_elf: Optional[Dict],
    shuf_foil: Optional[Dict],
    xfer: Optional[Dict],
) -> Tuple[List[Dict], Dict[str, Optional[str]]]:
    """Evaluate all 9 falsifiable Gate v4.D criteria across the ladder."""
    max_sq_def = max((r["v4_observables"]["shape"]["sq_def_q16"] for r in rungs), default=0)
    last = rungs[-1] if rungs else None

    def _g1_pass(r: Dict) -> bool:
        sh = r["v4_observables"]["shape"]
        if sh["canon"] <= 0 or sh["merged_probes"] <= 0:
            return False
        if max_sq_def > 0 and sh["sq_def_q16"] * 10 <= max_sq_def:
            return True
        return sh["sq_def_q16"] == 0 and r["detail"]["codec_plain_acc"] >= 0.80

    def _g2_pass(r: Dict) -> bool:
        co = r["v4_observables"]["cosets"]
        return co["leaves"] > 0 and co["coll"] == 0 and co["purity_pm"] >= 800

    def _g3_pass(r: Dict) -> bool:
        sh = r["v4_observables"]["shape"]
        return (
            sh["id_match_pm"] >= 900
            and r["criteria"]["c2_cipher_invariance"] >= 0.90
            and r["detail"]["cipher_s1_acc"] >= 0.50
        )

    def _g4_pass(r: Dict) -> bool:
        if not xfer:
            return False
        mk = xfer["mean_by_k"]
        xfer_ok = any(mk.get(k, 0.0) >= 0.70 for k in ("k2", "k4", "k8"))
        return xfer_ok and r["v4_observables"]["quot"]["depth2_pm"] > 0

    def _g5_pass(r: Dict) -> bool:
        qt = r["v4_observables"]["quot"]
        ab_lv2 = r["ablations"].get("no-lv2", {})
        lv2_causal = qt["ablate_hit"] > 0 or ab_lv2.get("reply_diff_pm", 0) > 0
        return qt["depth2_pm"] > 150 and qt["tpow12_pm"] > 750 and lv2_causal

    def _g6_pass(r: Dict) -> bool:
        ab_sc = r["ablations"].get("no-scope", {})
        sc_causal = ab_sc.get("reply_diff_pm", 0) > 0 or ab_sc.get("role_acc_delta", 0.0) > 0
        return r["criteria"]["c5_role_persist_t63"] > 0.0 and sc_causal

    def _g7_pass(r: Dict) -> bool:
        b4 = r["beam4_quality"]["beam4"]
        sm = r["v4_observables"]["smith"]
        sm_ok = (not r["v4_observables"]["smith_present"]) or (sm["halt_dist"] == 0 and sm["lift_ret"] == 0)
        return r["v4_observables"]["smith_present"] and 55 <= b4["lock4_pm"] <= 120 and sm_ok

    def _g8_pass(r: Dict) -> bool:
        if not r["v4_observables"]["phase_present"]:
            return False
        ph = r["v4_observables"]["phase"]
        live_ok = ph.get("interf_cancel_pm", 0) > 0 and ph.get("beam_escape_ok", 0) > 0 and ph["millman_dep"] > 0
        persisted_ok = ph["interf_neg"] > 0 and ph["cancel"] > 0 and ph["millman_dep"] > 0
        return live_ok or persisted_ok

    def _g9_pass(r: Dict) -> bool:
        true_px0 = sen_iso["pixel_ports"] == 0 and (no_elf is None or no_elf["pixel_ports"] == 0)
        ck = r["v4_observables"]["cosets"]["cknna_pm"]
        sh_ck = shuf_foil["cknna_pm"] if shuf_foil else 0
        return true_px0 and r["status"]["rings_frames"] > 0 and ck > 160 and ck > sh_ck

    preds: List[Tuple[str, Callable[[Dict], bool]]] = [
        ("G1_square_defect_drop", _g1_pass),
        ("G2_coset_crystal_purity", _g2_pass),
        ("G3_shape_and_cipher", _g3_pass),
        ("G4_zero_shot_transfer_and_cascade", _g4_pass),
        ("G5_l2_bifurcation_and_tpow", _g5_pass),
        ("G6_role_swap_and_scope", _g6_pass),
        ("G7_beam4_lock_and_smith", _g7_pass),
        ("G8_phase_and_millman", _g8_pass),
        ("G9_cross_modal_cknna", _g9_pass),
    ]
    transitions: Dict[str, Optional[str]] = {
        name: next((r["size_label"] for r in rungs if fn(r)), None) for name, fn in preds
    }

    if last is None:
        return [], transitions

    sh = last["v4_observables"]["shape"]
    co = last["v4_observables"]["cosets"]
    qt = last["v4_observables"]["quot"]
    sc = last["v4_observables"]["scope"]
    ph = last["v4_observables"]["phase"]
    sm = last["v4_observables"]["smith"]
    b4 = last["beam4_quality"]["beam4"]
    ab_lv2 = last["ablations"].get("no-lv2", {})
    ab_sc = last["ablations"].get("no-scope", {})
    ab_sm = last["ablations"].get("no-smith-j", {})
    xfer_s = (
        f"k2/4/8={xfer['mean_by_k']['k2']:.2f}/{xfer['mean_by_k']['k4']:.2f}/{xfer['mean_by_k']['k8']:.2f}"
        if xfer
        else "skipped"
    )
    true_sen_px = sen_iso["pixel_ports"] if no_elf is None else max(sen_iso["pixel_ports"], no_elf["pixel_ports"])
    sh_ck = shuf_foil["cknna_pm"] if shuf_foil else None

    gates = [
        {
            "gate": "G1_square_defect_drop",
            "status": "PASS" if transitions["G1_square_defect_drop"] else "OPEN",
            "first_pass": transitions["G1_square_defect_drop"],
            "evidence": f"sq_def_q16={sh['sq_def_q16']} max_seen={max_sq_def} canon={sh['canon']} merged={sh['merged']}/{sh['merged_probes']}",
        },
        {
            "gate": "G2_coset_crystal_purity",
            "status": "PASS" if transitions["G2_coset_crystal_purity"] else "OPEN",
            "first_pass": transitions["G2_coset_crystal_purity"],
            "evidence": f"leaves={co['leaves']} coll={co['coll']} purity_pm={co['purity_pm']} metamers={co['metamers']} i3_syn={co['i3_syn']} roles={co['roles']} gap_m={last['v4_observables']['spectral_gap_m']}",
        },
        {
            "gate": "G3_shape_and_cipher",
            "status": "PASS" if transitions["G3_shape_and_cipher"] else "OPEN",
            "first_pass": transitions["G3_shape_and_cipher"],
            "evidence": f"id_match_pm={sh['id_match_pm']} cipher_ratio={last['criteria']['c2_cipher_invariance']:.3f} codec_acc={last['detail']['codec_plain_acc']:.3f} s1_acc={last['detail']['cipher_s1_acc']:.3f}",
        },
        {
            "gate": "G4_zero_shot_transfer_and_cascade",
            "status": "PASS" if transitions["G4_zero_shot_transfer_and_cascade"] else "OPEN",
            "first_pass": transitions["G4_zero_shot_transfer_and_cascade"],
            "evidence": f"{xfer_s} wiggles={sh['wiggles']} depth2_pm={qt['depth2_pm']}",
        },
        {
            "gate": "G5_l2_bifurcation_and_tpow",
            "status": "PASS" if transitions["G5_l2_bifurcation_and_tpow"] else "OPEN",
            "first_pass": transitions["G5_l2_bifurcation_and_tpow"],
            "evidence": f"l2_qp={qt['l2_qports']} depth2_pm={qt['depth2_pm']} tpow12_pm={qt['tpow12_pm']} ablate_hit={qt['ablate_hit']} no_lv2_diff_pm={ab_lv2.get('reply_diff_pm', 'n/a')}",
        },
        {
            "gate": "G6_role_swap_and_scope",
            "status": "PASS" if transitions["G6_role_swap_and_scope"] else "OPEN",
            "first_pass": transitions["G6_role_swap_and_scope"],
            "evidence": f"t63={last['criteria']['c5_role_persist_t63']:.2f} mp_viol={sc['mp_viol']} splits={sc['splits']} no_scope_diff_pm={ab_sc.get('reply_diff_pm', 'n/a')}",
        },
        {
            "gate": "G7_beam4_lock_and_smith",
            "status": "PASS" if transitions["G7_beam4_lock_and_smith"] else ("PENDING_V4D" if not last["v4_observables"]["smith_present"] else "OPEN"),
            "first_pass": transitions["G7_beam4_lock_and_smith"],
            "evidence": f"lock4_pm={b4['lock4_pm']} amnesia_pm={b4['amnesia_pm']} smith={last['v4_observables']['smith_present']} halt_dist={sm['halt_dist']} lift_ret={sm['lift_ret']} no_smith_j={ab_sm.get('beam4_lock4_delta_pm', 'n/a')}",
        },
        {
            "gate": "G8_phase_and_millman",
            "status": "PASS" if transitions["G8_phase_and_millman"] else ("PENDING_V4D" if not last["v4_observables"]["phase_present"] else "OPEN"),
            "first_pass": transitions["G8_phase_and_millman"],
            "evidence": (
                f"phase={last['v4_observables']['phase_present']} interf=+{ph['interf_pos']}/-{ph['interf_neg']} "
                f"cancel={ph['cancel']} icanc_pm={ph.get('interf_cancel_pm', 0)} esc={ph.get('beam_escape_ok', 0)} "
                f"heat={ph['millman_heat']} dep={ph['millman_dep']} gamma={ph['turn_gamma']} "
                f"forbid_lt_2m16={last['detail'].get('forbid_lt_2m16', False)}"
            ),
        },
        {
            "gate": "G9_cross_modal_cknna",
            "status": "PASS" if transitions["G9_cross_modal_cknna"] else "OPEN",
            "first_pass": transitions["G9_cross_modal_cknna"],
            "evidence": f"sen_px={true_sen_px} mixed_px={last['status']['pixel_ports']} rings_fr={last['status']['rings_frames']} mem_ep={last['v4_observables']['membrane']['episodes']} mknn_pm={co['mknn_pm']} cknna_pm={co['cknna_pm']} shuf_cknna={sh_ck} gap={last['criteria']['c8_sensory_foil_gap']:+.2f}",
        },
    ]
    return gates, transitions


# ---------------------------------------------------------------------------
# Terminal & Markdown Reporting
# ---------------------------------------------------------------------------

def format_markdown(report: Dict) -> str:
    lines: List[str] = [
        f"# Grokking Laboratory Report ({report['version']})",
        "",
        f"- Binary: `{report['binary']}`",
        f"- Primary regime: `{report['primary_regime']}` (CLI `--regime {report['regime_mode']}`)",
        f"- Card mode: `{report['card_mode']}` | Beam: `{report['beam']}` | Elapsed: `{report['elapsed_s']:.2f}s`",
        f"- ELF stub: `{report['elf_stub_len']} B` (`sha256={report['elf_stub_sha256']}`)",
        "",
        "## Ladder Overview",
        "",
        "| Size | s | mix_px | bin_low | sym/sen/bin | st/N | c1 | c2_50 | s1 | c3 | c4 | t63 | t255 | gap | spl30 | f<2^-16 | rings_fr | mem_ep |",
        "|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for r in report["rungs"]:
        st = r["status"]
        c = r["criteria"]
        d = r["detail"]
        mem = r["v4_observables"]["membrane"]
        sep = f"{st['codec_sym_bytes']}/{st['codec_sen_bytes']}/{st['codec_bin_bytes']}"
        lines.append(
            f"| {r['size_label']} | {r['elapsed_s']:.2f} | {st['pixel_ports']} | {st['bin_low']} | {sep} "
            f"| {c['c6_state_bytes_ratio']:.2f} | {c['c1_codec_ood_acc']:.2f} | {d['c2_spaced_50q_acc']:.2f} "
            f"| {d['cipher_s1_acc']:.2f} | {c['c3_cut_sr_clean']:.2f} | {c['c4_non_abelian_order']:.2f} "
            f"| {c['c5_role_persist_t63']:.2f} | {c['c5_role_persist_t255']:.2f} | {c['c8_sensory_foil_gap']:+.2f} "
            f"| {d['splice_rate_30']:.2f} | {d['forbid_lt_2m16']} | {st['rings_frames']} | {mem['episodes']} |"
        )
    ic = report.get("interleaved_control")
    if ic:
        lines.extend([
            "",
            "## Short-Interleaved Adversarial Control",
            "",
            "| Size | adj | a_slices | c2_50 | s1 | spl30 (same/nl) | f_max_p | f<2^-16 | live_ab_lv2 |",
            "|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
        ])
        for r in ic["rungs"]:
            d = r["detail"]
            lr = r["v4_observables"]["live_rollout"]
            lines.append(
                f"| {r['size_label']} | {r['stream']['prose_code_adj_count']} | {r['stream']['track_a_slices']} "
                f"| {d['c2_spaced_50q_acc']:.2f} | {d['cipher_s1_acc']:.2f} "
                f"| {d['splice_rate_30']:.2f} ({d['splice_same_line_rate_30']:.2f}/{d['splice_post_nl_rate_30']:.2f}) "
                f"| {d['forbid_max_first_prob']:.2e} | {d['forbid_lt_2m16']} "
                f"| {lr['live_lv2_ablate_hit_rows']}/{lr['live_lv2_ablate_total_rows']} |"
            )
    lines.extend([
        "",
        "## Live v4.C / v4.D Observables & `beam4` Quality",
        "",
        "| Size | shape(cd/cn/id/sq/gcd) | coset(lv/pur/col/met/ck) | rel(born/asym) | scope(p/mp/sp) | quot(qp/d2/tp12/ab) | b4_lock4 | amnesia |",
        "|---:|---:|---:|---:|---:|---:|---:|---:|",
    ])
    for r in report["rungs"]:
        o = r["v4_observables"]
        sh, co, rf, sc, qt = o["shape"], o["cosets"], o["relframe"], o["scope"], o["quot"]
        b4 = r["beam4_quality"]["beam4"]
        lines.append(
            f"| {r['size_label']} "
            f"| {sh['codecs']}/{sh['canon']}/{sh['id_match_pm']}/{sh['sq_def_q16']}/{sh['smith_gcd']} "
            f"| {co['leaves']}/{co['purity_pm']}/{co['coll']}/{co['metamers']}/{co['cknna_pm']} "
            f"| {rf['born']}/{rf['asym']} "
            f"| {sc['portals']}/{sc['mp_viol']}/{sc['splits']} "
            f"| {qt['l2_qports']}/{qt['depth2_pm']}/{qt['tpow12_pm']}/{qt['ablate_hit']} "
            f"| {b4['lock4_pm']:.0f} | {b4['amnesia_pm']} |"
        )
    if report.get("ablations_detected"):
        lines.extend(["", f"Detected runtime ablations: `{', '.join(report['ablations_detected'])}`", ""])
    lines.extend([
        "",
        "## 9-Gate Phase-Transition Summary",
        "",
        "| Gate | Status | First Pass | Evidence (largest rung) |",
        "|---|---|---|---|",
    ])
    for g in report["gates_9"]:
        lines.append(f"| `{g['gate']}` | **{g['status']}** | `{g['first_pass']}` | {g['evidence']} |")
    si = report.get("sensory_isolation", {})
    if si:
        lines.extend([
            "",
            f"- **Sensory isolation (pure Track d):** `pixel_ports={si['pixel_ports']}`, `frames={si['frames']}`, "
            f"`rings_frames={si['rings_frames']}`, `membrane_episodes={si['membrane_episodes']}`, "
            f"`sym/sen/bin={si['codec_sym_bytes']}/{si['codec_sen_bytes']}/{si['codec_bin_bytes']}`",
        ])
    ne = report.get("mixed_no_elf_check")
    if ne:
        lines.append(
            f"- **Mixed stream ELF-free control ({ne['n_bytes']} B):** `pixel_ports={ne['pixel_ports']}`, "
            f"`rings_frames={ne['rings_frames']}`, `membrane_episodes={ne['membrane_episodes']}`"
        )
    sf = report.get("shuffled_control")
    if sf:
        lines.append(
            f"- **Shuffled-label foil ({sf['n_bytes']} B):** `mknn_pm={sf['mknn_pm']}`, "
            f"`cknna_pm={sf['cknna_pm']}`, `sensory_true_acc={sf['sensory_true_acc']:.3f}`"
        )
    xf = report.get("transfer_probe")
    if xf:
        c1s = xf.get("targets", {}).get("cipher_s1_c1", {})
        lines.append(
            f"- **Zero-shot k-anchor transfer:** `k2={xf['mean_by_k']['k2']:.3f}`, "
            f"`k4={xf['mean_by_k']['k4']:.3f}`, `k8={xf['mean_by_k']['k8']:.3f}` | "
            f"`cipher_s1_c1 k2/4/8={c1s.get('k2', 0.0):.3f}/{c1s.get('k4', 0.0):.3f}/{c1s.get('k8', 0.0):.3f}`"
        )
    s256 = report.get("s256_equivariance")
    if s256:
        lines.extend([
            "",
            f"## Automated S_256 Gauge-Equivariance Gate: **{s256['status']}**",
            "",
            "| Bijection | IO Mode | struct_eq | equiv_rate | acc_Δ | nll_Δ (mb) | diffs |",
            "|---|---|---|---|---:|---:|---|",
        ])
        for bname, ent in s256["bijections"].items():
            er = f"{ent['reply_equiv_rate']:.3f}" if "reply_equiv_rate" in ent else "n/a"
            ad = f"{ent['ans_acc_delta']:.3f}" if "ans_acc_delta" in ent else "n/a"
            nd = str(ent["nll_mb_delta"]) if "nll_mb_delta" in ent else "n/a"
            diffs = ",".join(sorted(ent["struct_diffs"])) if ent["struct_diffs"] else "-"
            lines.append(f"| `{bname}` | `{ent['io_mode']}` | `{ent['struct_equal']}` | {er} | {ad} | {nd} | `{diffs}` |")
    lines.append("")
    return "\n".join(lines)


def print_table(report: Dict) -> None:
    print(f"=== grokking_lab {report['version']} regime={report['primary_regime']} ({report['card_mode']}, total {report['elapsed_s']:.2f}s) ===")
    hdr = (
        f"{'size':>5s} {'s':>5s} {'px':>3s} {'sym/sen/bin':>18s} "
        f"{'st/N':>6s} {'c1':>5s} {'c2_50':>5s} {'s1':>5s} {'c3':>5s} {'c4':>5s} {'t63':>5s} {'t255':>5s} {'spl30':>5s} {'f<16':>5s} {'adj':>3s}"
    )
    print(hdr)
    for r in report["rungs"]:
        st = r["status"]
        c = r["criteria"]
        d = r["detail"]
        sep = f"{st['codec_sym_bytes']}/{st['codec_sen_bytes']}/{st['codec_bin_bytes']}"
        print(
            f"{r['size_label']:>5s} {r['elapsed_s']:5.2f} {st['pixel_ports']:3d} {sep:>18s} "
            f"{c['c6_state_bytes_ratio']:6.2f} {c['c1_codec_ood_acc']:5.2f} {d['c2_spaced_50q_acc']:5.2f} "
            f"{d['cipher_s1_acc']:5.2f} {c['c3_cut_sr_clean']:5.2f} {c['c4_non_abelian_order']:5.2f} "
            f"{c['c5_role_persist_t63']:5.2f} {c['c5_role_persist_t255']:5.2f} {d['splice_rate_30']:5.2f} "
            f"{'Y' if d['forbid_lt_2m16'] else 'N':>5s} {r['stream']['prose_code_adj_count']:3d}"
        )
    print("  -- v4.C / v4.D / v5.1 live observables & beam4 quality --")
    print(f"  {'size':>5s} {'shape(cd/cn/id/sq)':>18s} {'coset(lv/pur/col/ck)':>20s} {'rf(b/a)':>10s} {'sc(p/mp/s)':>11s} {'q(p/d2/tp/h)':>13s} {'lk4':>4s} {'amn':>4s} {'cb_ic/es/dp':>12s}")
    for r in report["rungs"]:
        o = r["v4_observables"]
        sh, co, rf, sc, qt, ph = o["shape"], o["cosets"], o["relframe"], o["scope"], o["quot"], o["phase"]
        b4 = r["beam4_quality"]["beam4"]
        sh_s = f"{sh['codecs']}/{sh['canon']}/{sh['id_match_pm']}/{sh['sq_def_q16']}"
        cb_s = f"{ph.get('interf_cancel_pm', 0)}/{ph.get('beam_escape_ok', 0)}/{ph['millman_dep']}"
        print(
            f"  {r['size_label']:>5s} {sh_s:>18s}"
            + f" {co['leaves']}/{co['purity_pm']}/{co['coll']}/{co['cknna_pm']}".rjust(21)
            + f" {rf['born']}/{rf['asym']}".rjust(11)
            + f" {sc['portals']}/{sc['mp_viol']}/{sc['splits']}".rjust(12)
            + f" {qt['l2_qports']}/{qt['depth2_pm']}/{qt['tpow12_pm']}/{qt['ablate_hit']}".rjust(14)
            + f" {b4['lock4_pm']:4.0f} {b4['amnesia_pm']:4d} {cb_s:>12s}"
        )
    ic = report.get("interleaved_control")
    if ic:
        print("  -- interleaved adversarial control --")
        for r in ic["rungs"]:
            d = r["detail"]
            lr = r["v4_observables"]["live_rollout"]
            print(
                f"    {r['size_label']:>5s} adj={r['stream']['prose_code_adj_count']:<3d} "
                f"a_sl={r['stream']['track_a_slices']:<3d} c2_50={d['c2_spaced_50q_acc']:.2f} "
                f"s1={d['cipher_s1_acc']:.2f} spl30={d['splice_rate_30']:.2f}"
                f"(same={d['splice_same_line_rate_30']:.2f}/nl={d['splice_post_nl_rate_30']:.2f}) "
                f"fmax={d['forbid_max_first_prob']:.2e} f<16={'Y' if d['forbid_lt_2m16'] else 'N'} "
                f"ab_lv2={lr['live_lv2_ablate_hit_rows']}/{lr['live_lv2_ablate_total_rows']}"
            )
    si = report.get("sensory_isolation", {})
    if si:
        print(
            f"  sensory_isolation: frames={si['frames']} pixel_ports={si['pixel_ports']} "
            f"rings_fr={si['rings_frames']} mem_ep={si['membrane_episodes']} "
            f"sym/sen/bin={si['codec_sym_bytes']}/{si['codec_sen_bytes']}/{si['codec_bin_bytes']}"
        )
    ne = report.get("mixed_no_elf_check")
    if ne:
        print(
            f"  mixed_no_elf({ne['n_bytes']}B): pixel_ports={ne['pixel_ports']} "
            f"rings_fr={ne['rings_frames']} mem_ep={ne['membrane_episodes']}"
        )
    sf = report.get("shuffled_control")
    if sf:
        print(
            f"  cyclic_shift_foil({sf['n_bytes']}B): mknn_pm={sf['mknn_pm']} "
            f"cknna_pm={sf['cknna_pm']} sen_acc={sf['sensory_true_acc']:.3f}"
        )
    lr = report.get("long_record_check")
    if lr:
        print(f"  long_rec_ok: {lr['long_rec_ok']} (mem_verbatim={lr['mem_verbatim']} tail_hit={lr['tail_hit']} octets={lr['heard_octets']}/{lr['expected_octets']})")
    rt = report.get("roundtrip_check")
    if rt:
        print(f"  roundtrip_ok: {rt['roundtrip_ok']} (tags={rt['has_tags']} st_eq={rt['status_equal']} rep_eq={rt['replies_equal']} cknna_pm={rt['cknna_pm']})")
    xf = report.get("transfer_probe")
    if xf:
        mk = xf["mean_by_k"]
        c1s = xf.get("targets", {}).get("cipher_s1_c1", {})
        print(
            f"  transfer_k2/4/8: {mk['k2']:.3f} / {mk['k4']:.3f} / {mk['k8']:.3f} | "
            f"cipher_s1_c1={c1s.get('k2', 0.0):.3f}/{c1s.get('k4', 0.0):.3f}/{c1s.get('k8', 0.0):.3f}"
        )
    s256 = report.get("s256_equivariance")
    if s256:
        print(f"  s256_equivariance: {s256['status']} (failures={s256['failures']})")
        for bname, ent in s256["bijections"].items():
            er = f"{ent['reply_equiv_rate']:.3f}" if "reply_equiv_rate" in ent else "n/a"
            nd = str(ent["nll_mb_delta"]) if "nll_mb_delta" in ent else "n/a"
            print(f"    {bname:<20s} struct_eq={str(ent['struct_equal']):<5s} equiv={er:<5s} nll_d={nd:<5s} diffs={list(ent['struct_diffs'])}")
    if report.get("ablations_detected"):
        print("  ablations_detected:", report["ablations_detected"])
    print("  -- 9-Gate Phase-Transition Table --")
    for g in report["gates_9"]:
        print(f"    {g['gate']:<34s} {g['status']:<11s} first={str(g['first_pass']):<5s} | {g['evidence']}")
    print("  phase_transitions:", report["phase_transitions"])


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Deterministic small-sample grokking & S_256 equivariance lab (v5.1).")
    ap.add_argument("--bin", default="build/athena", help="Path to athena binary")
    ap.add_argument("--card", action="store_true", help="Run on GPU card instead of card=here")
    ap.add_argument("--sizes", default=DEFAULT_SIZES, help="Comma-separated sizes (e.g. 8K,32K,128K)")
    ap.add_argument(
        "--regime",
        choices=("contiguous", "interleaved", "both"),
        default="both",
        help="Track/document regime: pure contiguous docs, short-interleaved control, or both (default)",
    )
    ap.add_argument("--beam", type=int, default=0, help="Beam width for primary athena say probes (0 = greedy)")
    ap.add_argument("--timeout", type=int, default=300, help="Per-CLI timeout in seconds")
    ap.add_argument("--ablations", default="auto", help="auto | none | comma-separated ablation flags")
    ap.add_argument("--skip-controls", action="store_true", help="Skip auxiliary ELF-free, shuffled-foil, transfer, and S_256 probes")
    ap.add_argument("--strict-s256", action="store_true", help="Exit non-zero if automated S_256 gauge-equivariance gate fails")
    ap.add_argument("--out", default=None, help="Optional JSON output path")
    ap.add_argument("--md", default=None, help="Optional Markdown summary output path")
    args = ap.parse_args(argv)

    if not os.path.isfile(args.bin):
        print(f"error: binary not found: {args.bin}", file=sys.stderr)
        return 1

    t0 = time.monotonic()
    size_specs = [(tok.strip(), parse_size(tok)) for tok in args.sizes.split(",") if tok.strip()]
    splits = CBP.build_table_splits()
    CBP.verify_split_disjoint(splits)
    dyck_tr, _ = CBP.build_dyck_cases()
    code_cases = CBP.build_def_and_trace_cases()
    elf_blob = build_elf_stub_bytes()
    cli = AthenaLabCLI(args.bin, use_card=args.card, beam=args.beam, timeout=args.timeout)

    primary_regime = "interleaved" if args.regime == "interleaved" else "contiguous"
    sen_iso = check_sensory_isolation(cli)
    rungs = [
        eval_rung(cli, label, n_bytes, splits, dyck_tr, code_cases, elf_blob, args.ablations, regime=primary_regime)
        for label, n_bytes in size_specs
    ]

    interleaved_ctrl = None
    if args.regime == "both":
        ctrl_rungs = [
            eval_rung(cli, label, n_bytes, splits, dyck_tr, code_cases, elf_blob, args.ablations, regime="interleaved")
            for label, n_bytes in size_specs
        ]
        interleaved_ctrl = {
            "regime": "interleaved",
            "rungs": ctrl_rungs,
            "phase_transitions": compute_phase_transitions(ctrl_rungs),
        }

    no_elf = None
    shuf_foil = None
    xfer = None
    s256_eq = None
    long_rec = None
    roundtrip = None
    if not args.skip_controls and size_specs:
        ctrl_bytes = min(128 * 1024, max(n for _, n in size_specs))
        no_elf = check_mixed_no_elf(cli, ctrl_bytes, splits, dyck_tr, code_cases)
        shuf_foil = check_shuffled_label_foil(cli, ctrl_bytes, splits, dyck_tr, code_cases, elf_blob)
        xfer = run_transfer_probe(cli, splits, dyck_tr, code_cases)
        s256_eq = check_s256_equivariance(cli, splits, dyck_tr, code_cases)
        long_rec = check_long_record(cli)
        roundtrip = check_checkpoint_roundtrip(cli, ctrl_bytes, splits, dyck_tr, code_cases, elf_blob)

    gates_9, gate_transitions_9 = evaluate_9_gates(rungs, sen_iso, no_elf, shuf_foil, xfer)
    detected_abs = sorted({k for r in rungs for k in r["ablations"].keys()})

    report = {
        "panel": "grokking_lab",
        "version": "v5.2",
        "regime_mode": args.regime,
        "primary_regime": primary_regime,
        "binary": cli.binary,
        "card_mode": "card" if cli.use_card else "card=here",
        "beam": cli.beam,
        "elapsed_s": round(time.monotonic() - t0, 3),
        "elf_stub_len": len(elf_blob),
        "elf_stub_sha256": hashlib.sha256(elf_blob).hexdigest()[:16],
        "infix_ops": dict(EXPECTED_INFIX_OPS),
        "ablations_detected": detected_abs,
        "sensory_isolation": sen_iso,
        "mixed_no_elf_check": no_elf,
        "shuffled_control": shuf_foil,
        "transfer_probe": xfer,
        "s256_equivariance": s256_eq,
        "long_record_check": long_rec,
        "roundtrip_check": roundtrip,
        "rungs": rungs,
        "interleaved_control": interleaved_ctrl,
        "gates_9": gates_9,
        "gate_transitions_9": gate_transitions_9,
        "phase_transitions": compute_phase_transitions(rungs),
    }
    print_table(report)
    if args.out:
        out_dir = os.path.dirname(os.path.abspath(args.out))
        if out_dir:
            os.makedirs(out_dir, exist_ok=True)
        with open(args.out, "w", encoding="utf-8") as f:
            json.dump(report, f, indent=2)
            f.write("\n")
        print(f"  wrote JSON: {args.out}")
    if args.md:
        md_dir = os.path.dirname(os.path.abspath(args.md))
        if md_dir:
            os.makedirs(md_dir, exist_ok=True)
        with open(args.md, "w", encoding="utf-8") as f:
            f.write(format_markdown(report))
        print(f"  wrote MD:   {args.md}")
    if args.strict_s256 and s256_eq is not None and s256_eq["status"] != "PASS":
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
