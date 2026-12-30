#!/usr/bin/env python3
"""Deterministic zero-private-data small-sample grokking & information-economy ladder (8 KiB -> 16 MiB).

Pure Python 3 stdlib only. Zero PRNG / random seeds. Builds a deterministic mixed
multi-domain stream at each target size N in {8K, 32K, 128K, 512K, 2M, 8M, 16M}:
  - 25% Track (a): 7-codec arithmetic-to-code + S_256 cipher + cut_SR + Dyck + non-abelian def/traces
  - 20% Track (b): Chiral 3-cycles (A->B->C->A) + role-swap persistence probes at t in {1,3,7,15,31,63}
  - 40% Track (c): Self-contained synthetic prose + C23/Python snippets + tiny stripped ELF bytes
  - 15% Track (d): Compact sensory waves & 8x8 glyph rasters framed symmetrically for PortCodec
                   paired with symbolic class labels, plus shuffled-label foil evaluation.

Evaluates each rung through `build/athena` (`new`, `hear`, `status`, `geom`, `say`)
and tracks all 9 grokking phase-transition criteria across N.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Dict, List, Optional, Sequence, Tuple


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

DEFAULT_SIZES = "8K,32K,128K,512K,2M,8M,16M"
PERSIST_LAGS: Tuple[int, ...] = (1, 3, 7, 15, 31, 63)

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
        # Clockwise: A -> B -> C -> A
        return (
            f"{a} {v1} {b}. {b} {v2} {c}. {c} {v3} {a}. next_after({c})={a}\n"
        ).encode("ascii")
    # Counter-clockwise: A -> C -> B -> A
    return (
        f"{a} {v1} {c}. {c} {v2} {b}. {b} {v3} {a}. next_after({b})={a}\n"
    ).encode("ascii")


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
    out = bytearray()
    idx = 0
    while len(out) < target:
        out.extend(chiral_cycle_block(idx))
        lag = PERSIST_LAGS[idx % len(PERSIST_LAGS)]
        # Favor shorter lags early so small rungs (8K) still cover all lags cleanly.
        if target < 24576 and lag > 15:
            lag = PERSIST_LAGS[idx % 4]
        out.extend(role_swap_block(idx, lag))
        idx += 1
    return bytes(out[:target])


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
    # Clean deterministic fallback minimal ELF64 header + x86-64 machine-code stub.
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


def build_track_c_bytes(target: int, elf_blob: bytes) -> bytes:
    out = bytearray()
    clean_guard = b"# clean symbolic boundary window restoring UTF-8 printable text parsing.\n"
    idx = 0
    while len(out) < target:
        s = PROSE_SUBJ[idx % len(PROSE_SUBJ)]
        v = PROSE_VERB[(idx * 3) % len(PROSE_VERB)]
        o = PROSE_OBJ[(idx * 5) % len(PROSE_OBJ)]
        out.extend(f"{s} {v} {o}.\n".encode("ascii"))
        if idx % 2 == 0:
            out.extend(C23_SNIPPETS[(idx // 2) % len(C23_SNIPPETS)].encode("ascii"))
        else:
            out.extend(PY_SNIPPETS[(idx // 2) % len(PY_SNIPPETS)].encode("ascii"))
        # Inject ELF binary span periodically (ensuring >= 1 ELF span even at 8 KiB).
        if idx == 0 or idx % 8 == 4:
            slice_len = min(len(elf_blob), max(128, target // 16))
            if len(out) + slice_len + len(clean_guard) <= target:
                out.extend(elf_blob[:slice_len])
                out.extend(b"\n")
                out.extend(clean_guard)
        idx += 1
    return bytes(out[:target])


# ---------------------------------------------------------------------------
# Track (d): Compact sensory waves & 8x8 glyph rasters framed for PortCodec
# ---------------------------------------------------------------------------

GLYPH_SPECS: Tuple[Tuple[str, bytes], ...] = (
    ("box", b"B"),
    ("bar", b"I"),
    ("diag", b"D"),
    ("cross", b"X"),
    ("wave_tri", b"T"),
    ("wave_sq", b"S"),
)
FOIL_MAP: Dict[str, str] = {
    "box": "cross",
    "bar": "diag",
    "diag": "bar",
    "cross": "box",
    "wave_tri": "wave_sq",
    "wave_sq": "wave_tri",
}


def make_sensory_64(kind: str, phase: int) -> bytes:
    """Produce a 64-byte native sensory turn with values strictly in [0..7] and >=2 distinct values."""
    vals = bytearray(64)
    shift = phase % 3
    if kind == "box":
        for r in range(8):
            for c in range(8):
                on = 1 <= r <= 6 and 1 <= c <= 6 and (r in (1, 6) or c in (1, 6))
                vals[r * 8 + c] = 5 if on else (1 if ((r + c + phase) % 19 == 0) else 0)
    elif kind == "bar":
        col = 2 + (phase % 3)
        for r in range(8):
            for c in range(8):
                vals[r * 8 + c] = 6 if (c == col or c == col + 1) and 1 <= r <= 6 else 0
    elif kind == "diag":
        for r in range(8):
            for c in range(8):
                vals[r * 8 + c] = 4 if abs(r - c) <= shift % 2 else 0
    elif kind == "cross":
        mid = 3 + (phase % 2)
        for r in range(8):
            for c in range(8):
                vals[r * 8 + c] = 7 if (r == mid or c == mid) else 0
    elif kind == "wave_tri":
        period = 8 + 4 * (phase % 3)
        for i in range(64):
            t = (i + phase * 3) % period
            half = period // 2
            v = t if t < half else (period - t)
            vals[i] = min(7, (v * 7) // max(1, half))
    elif kind == "wave_sq":
        period = 8 + 4 * (phase % 2)
        for i in range(64):
            vals[i] = 6 if ((i + phase * 2) % period) < (period // 2) else 1
    else:
        raise ValueError(f"unknown sensory kind: {kind}")
    return bytes(vals)


def sensory_record(kind: str, tag: bytes, phase: int, label_override: Optional[str] = None) -> bytes:
    """Symmetric delimiter frame matching PortCodec (src/athena/codec.c line 135)."""
    label = label_override if label_override is not None else kind
    payload = make_sensory_64(kind, phase)
    return tag + payload + tag + b"\n" + f"kind={label}\n".encode("ascii")


def build_track_d_records(target: int) -> List[bytes]:
    """Emit whole symmetrically-framed sensory records fitting within `target` bytes."""
    recs: List[bytes] = []
    total = 0
    idx = 0
    while True:
        kind, tag = GLYPH_SPECS[idx % len(GLYPH_SPECS)]
        rec = sensory_record(kind, tag, idx)
        if total + len(rec) > target:
            break
        recs.append(rec)
        total += len(rec)
        idx += 1
    return recs


def build_track_d_eval() -> List[Tuple[bytes, bytes, bytes]]:
    """Return (prompt, true_label, foil_label) triples for sensory grounding & foil gap."""
    evals = []
    for k in range(12):
        kind, tag = GLYPH_SPECS[k % len(GLYPH_SPECS)]
        payload = make_sensory_64(kind, 100 + k)
        pr = tag + payload + tag + b"\nkind="
        evals.append((pr, kind.encode("ascii"), FOIL_MAP[kind].encode("ascii")))
    return evals


# ---------------------------------------------------------------------------
# Full mixed-stream builder (exact size N bytes, deterministic SHA-256)
# ---------------------------------------------------------------------------

def parse_size(tok: str) -> int:
    s = tok.strip().upper()
    if s.endswith("KIB") or s.endswith("K"):
        return int(s.rstrip("KIB")) * 1024
    if s.endswith("MIB") or s.endswith("M"):
        return int(s.rstrip("MIB")) * 1024 * 1024
    return int(s)


def build_mixed_stream(n_bytes: int, splits: Dict, dyck_tr: List, code_cases: Dict, elf_blob: bytes) -> Tuple[bytes, Dict]:
    """Assemble exact `n_bytes` mixed stream in 25% / 20% / 40% / 15% proportions."""
    t_a = (n_bytes * 25) // 100
    t_b = (n_bytes * 20) // 100
    t_d = (n_bytes * 15) // 100
    t_c = n_bytes - t_a - t_b - t_d

    # Track (a): 7-codec + S_256 cipher (sigma_1) + cut_SR + Dyck + def/trace
    joint_plain = CBP.build_joint_plain_stream(splits, dyck_tr, code_cases)
    sigma1 = CBP.make_sigma1_printable(joint_plain)
    all_a_chunks = (
        CBP.render_codec_corpus("c1_infix", splits, repeats=1),
        CBP.render_codec_corpus("c2_spaced", splits, repeats=1),
        CBP.render_codec_corpus("c3_call_eq", splits, repeats=1),
        CBP.render_codec_corpus("c4_call_arrow", splits, repeats=1),
        CBP.render_codec_corpus("c5_call_nl", splits, repeats=1),
        CBP.render_codec_corpus("c6_postfix", splits, repeats=1),
        CBP.render_codec_corpus("c7_reg", splits, repeats=1),
        CBP.apply_cipher(joint_plain, sigma1),
        b"".join(
            CBP.format_dyck_infix(op2, op1, a, b, c, ans)[0] + CBP.format_dyck_call(op2, op1, a, b, c, ans)[0]
            for op2, op1, a, b, c, ans in dyck_tr
        ),
        code_cases["def_train"] + code_cases["trace_train"],
    )
    a_buf = bytearray()
    ci = 0
    while len(a_buf) < t_a:
        chunk = all_a_chunks[ci % len(all_a_chunks)]
        # Interleave small balanced slices so even 8K sees ALL 7 codecs, cipher, Dyck, and code!
        slice_sz = min(len(chunk), max(192, t_a // len(all_a_chunks)))
        off = ((ci // len(all_a_chunks)) * slice_sz) % max(1, len(chunk))
        part = chunk[off : off + slice_sz]
        if not part:
            part = chunk[:slice_sz]
        a_buf.extend(part)
        ci += 1
    track_a = bytes(a_buf[:t_a])

    track_b = build_track_b_bytes(t_b)
    d_recs = build_track_d_records(t_d)
    track_d = b"".join(d_recs)
    # Give any tiny whole-frame remainder from track_d to track_c so total is exact n_bytes
    # without ever splitting a 64-byte sensory frame across a boundary.
    t_c_adj = max(0, n_bytes - len(track_a) - len(track_b) - len(track_d) - 4)
    track_c = build_track_c_bytes(t_c_adj, elf_blob)

    # Interleave the 4 tracks cleanly in 4 deterministic rounds, keeping sensory frames intact.
    stream = bytearray()
    for r in range(4):
        for trk_idx, trk in enumerate((track_a, track_c, track_b, track_d)):
            if trk_idx == 3:
                lo = (len(d_recs) * r) // 4
                hi = (len(d_recs) * (r + 1)) // 4
                if lo < hi:
                    if stream and stream[-1:] != b"\n":
                        stream.extend(b"\n")
                    stream.extend(b"".join(d_recs[lo:hi]))
            else:
                lo = (len(trk) * r) // 4
                hi = (len(trk) * (r + 1)) // 4
                stream.extend(trk[lo:hi])
    raw = bytes(stream)
    if len(raw) < n_bytes:
        raw += b"\n" * (n_bytes - len(raw))
    elif len(raw) > n_bytes:
        raw = raw[:n_bytes]
    meta = {
        "target_bytes": n_bytes,
        "actual_bytes": len(raw),
        "track_a_bytes": len(track_a),
        "track_b_bytes": len(track_b),
        "track_c_bytes": len(track_c),
        "track_d_bytes": len(track_d),
        "sha256": hashlib.sha256(raw).hexdigest()[:16],
        "sigma1": sigma1,
    }
    return raw, meta


def _parse_geom_persist(geom_info: Dict) -> Dict:
    gp = geom_info.get("GEOM_PERSIST")
    if not gp:
        return {}
    out = {}
    for k in ("taps", "raw_tv_pm", "res_tv_pm"):
        if k in gp:
            out[k] = [int(x) for x in gp[k].split(",") if x]
    return out


def eval_rung(cli, size_label: str, n_bytes: int, splits: Dict, dyck_tr: List, code_cases: Dict, elf_blob: bytes) -> Dict:
    t0 = time.monotonic()
    stream, meta = build_mixed_stream(n_bytes, splits, dyck_tr, code_cases, elf_blob)
    sigma1 = meta.pop("sigma1")
    chiral_tests, role_tests = build_track_b_eval()
    sensory_tests = build_track_d_eval()

    with tempfile.TemporaryDirectory(prefix=f"athena_grok_{size_label}_") as root:
        data_path = os.path.join(root, f"mix_{size_label}.bin")
        sdir = os.path.join(root, "state")
        passage_path = os.path.join(root, "persist.tsv")
        with open(data_path, "wb") as f:
            f.write(stream)
        with open(passage_path, "w", encoding="utf-8") as f:
            filler = " ".join(NEUTRAL_FILLERS[:8]) + " " + " ".join(NEUTRAL_FILLERS[:8])
            f.write(f"Mara gave the key to Veda. \tVeda gave the key to Mara. \t{filler}\n")

        cli.new(sdir)
        cli.hear(sdir, [data_path])
        st = cli.status(sdir)
        geom = cli.geom(sdir, f"grok_{size_label}", passage_path)

        # 1) Codec-bridge & cipher & cut_SR & non-abelian evaluation batch
        q_codecs = splits["mod5"][1][:4] + splits["mod10"][1][:4]
        pr_c, ex_c = [], []
        for cd in ("c1_infix", "c3_call_eq", "c4_call_arrow", "c5_call_nl", "c6_postfix", "c7_reg"):
            for op, a, b in q_codecs[:4]:
                _, po, eo, _ = CBP.format_equation(cd, op, a, b)
                pr_c.append(po)
                ex_c.append(eo)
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

        all_prompts = pr_c + pr_s1 + pr_cut_o + pr_cut_p + pr_sw + pr_ch + pr_rl + pr_sn
        all_reps = cli.say_batch(sdir, all_prompts)

        off = 0
        rc = all_reps[off : off + len(pr_c)]; off += len(pr_c)
        rs1 = all_reps[off : off + len(pr_s1)]; off += len(pr_s1)
        rco = all_reps[off : off + len(pr_cut_o)]; off += len(pr_cut_o)
        rcp = all_reps[off : off + len(pr_cut_p)]; off += len(pr_cut_p)
        rsw = all_reps[off : off + len(pr_sw)]; off += len(pr_sw)
        rch = all_reps[off : off + len(pr_ch)]; off += len(pr_ch)
        rrl = all_reps[off : off + len(pr_rl)]; off += len(pr_rl)
        rsn = all_reps[off : off + len(pr_sn)]; off += len(pr_sn)

        codec_acc = sum(int(CBP.score_open_answer(r, e, (b"\n", b" "))[0]) for r, e in zip(rc, ex_c)) / max(1, len(ex_c))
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
        for r, e, lag in zip(rrl, ex_rl, rl_lags):
            role_by_lag[lag].append(int(CBP.score_open_answer(r, e, (b"\n", b" ", b"."))[0]))
        role_acc_by_lag = {f"t{lag}": round(sum(v) / max(1, len(v)), 6) for lag, v in role_by_lag.items()}
        max_persist_lag = max((lag for lag, v in role_by_lag.items() if (sum(v) / max(1, len(v))) >= 0.5), default=0)

        sn_true = sum(int(CBP.score_open_answer(r, e, (b"\n", b" "))[0]) for r, e in zip(rsn, ex_sn)) / max(1, len(ex_sn))
        sn_foil = sum(int(CBP.score_open_answer(r, fl, (b"\n", b" "))[0]) for r, fl in zip(rsn, fl_sn)) / max(1, len(fl_sn))

    state_ratio = st["state_bytes"] / max(1, n_bytes)
    port_sep_ok = (
        st["pixel_ports"] == 0
        and st["codec_sym_bytes"] > 0
        and st["codec_sen_bytes"] > 0
        and st["codec_bin_bytes"] > 0
    )

    gp = _parse_geom_persist(geom)
    elapsed_s = round(time.monotonic() - t0, 3)

    criteria = {
        "c1_codec_ood_acc": round(codec_acc, 6),
        "c2_cipher_invariance": round(cipher_ratio, 6),
        "c3_cut_sr_clean": round(cut_clean, 6),
        "c4_non_abelian_order": round(0.5 * (swap_acc + chiral_acc), 6),
        "c5_role_persist_t63": role_acc_by_lag["t63"],
        "c6_state_bytes_ratio": round(state_ratio, 6),
        "c7_portcodec_separation": port_sep_ok,
        "c8_sensory_foil_gap": round(sn_true - sn_foil, 6),
        "c9_geom_cosets_and_laws": st["cosets"] + st["joint_laws_alu"] + st["joint_laws_perm"],
    }

    return {
        "size_label": size_label,
        "elapsed_s": elapsed_s,
        "stream": meta,
        "status": {
            "state_bytes": st["state_bytes"],
            "lv0_vertices": st["lv0_vertices"],
            "lv0_ports": st["lv0_ports"],
            "lv0_units": st["lv0_units"],
            "pixel_ports": st["pixel_ports"],
            "lv1_vertices": st["lv1_vertices"],
            "cosets": st["cosets"],
            "joint_frames": st["joint_frames"],
            "joint_laws_alu": st["joint_laws_alu"],
            "joint_laws_perm": st["joint_laws_perm"],
            "codec_sym_bytes": st["codec_sym_bytes"],
            "codec_sen_bytes": st["codec_sen_bytes"],
            "codec_bin_bytes": st["codec_bin_bytes"],
            "shape_line_present": st["shape_line_present"],
            "shape_id": st["shape_id"],
        },
        "detail": {
            "codec_plain_acc": round(codec_acc, 6),
            "cipher_s1_acc": round(s1_acc, 6),
            "cut_open_acc": round(cut_o_hits / max(1, len(ex_cut_o)), 6),
            "cut_pre_acc": round(cut_p_hits / max(1, len(opts_cut_p)), 6),
            "trace_swap_acc": round(swap_acc, 6),
            "chiral_3cycle_acc": round(chiral_acc, 6),
            "role_persist_by_lag": role_acc_by_lag,
            "max_persist_lag_ge_50pct": max_persist_lag,
            "sensory_true_acc": round(sn_true, 6),
            "sensory_foil_acc": round(sn_foil, 6),
            "vertices_per_kib": round(st["lv0_vertices"] / max(1e-9, n_bytes / 1024.0), 4),
            "geom_persist": gp,
            "geom_adelic": geom.get("GEOM_ADELIC", {}),
            "geom_contour": geom.get("GEOM_CONTOUR", {}),
        },
        "criteria": criteria,
    }


def compute_phase_transitions(rungs: Sequence[Dict]) -> Dict[str, Optional[str]]:
    """Smallest N label crossing each grokking criterion threshold (None if unreached)."""
    thresholds = {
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
    out: Dict[str, Optional[str]] = {}
    for k, pred in thresholds.items():
        hit = next((r["size_label"] for r in rungs if pred(r)), None)
        out[k] = hit
    return out


def check_sensory_isolation(cli) -> Dict:
    """Verify Track (d) sensory frames alone route 100% of pixels to CODEC_SENSORY (pixel_ports == 0)."""
    d_recs = build_track_d_records(1024)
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
        "codec_sym_bytes": st["codec_sym_bytes"],
        "codec_sen_bytes": st["codec_sen_bytes"],
        "codec_bin_bytes": st["codec_bin_bytes"],
    }


def print_table(report: Dict) -> None:
    print(f"=== grokking_lab ({report['card_mode']}, total {report['elapsed_s']:.2f}s) ===")
    hdr = (
        f"{'size':>5s} {'s':>5s} {'px':>3s} {'sym/sen/bin':>17s} "
        f"{'st/N':>6s} {'c1':>5s} {'c2':>5s} {'c3':>5s} {'c4':>5s} {'t63':>5s} {'gap':>5s} {'c9':>4s}"
    )
    print(hdr)
    for r in report["rungs"]:
        st = r["status"]
        c = r["criteria"]
        sep = f"{st['codec_sym_bytes']}/{st['codec_sen_bytes']}/{st['codec_bin_bytes']}"
        print(
            f"{r['size_label']:>5s} {r['elapsed_s']:5.2f} {st['pixel_ports']:3d} {sep:>17s} "
            f"{c['c6_state_bytes_ratio']:6.2f} {c['c1_codec_ood_acc']:5.2f} {c['c2_cipher_invariance']:5.2f} "
            f"{c['c3_cut_sr_clean']:5.2f} {c['c4_non_abelian_order']:5.2f} {c['c5_role_persist_t63']:5.2f} "
            f"{c['c8_sensory_foil_gap']:+5.2f} {c['c9_geom_cosets_and_laws']:4d}"
        )
    if "sensory_isolation" in report:
        si = report["sensory_isolation"]
        print(
            f"  sensory_isolation: frames={si['frames']} pixel_ports={si['pixel_ports']} "
            f"sym/sen/bin={si['codec_sym_bytes']}/{si['codec_sen_bytes']}/{si['codec_bin_bytes']}"
        )
    print("  phase_transitions:", report["phase_transitions"])


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Deterministic small-sample grokking & information-economy ladder.")
    ap.add_argument("--bin", default="build/athena", help="Path to athena binary")
    ap.add_argument("--card", action="store_true", help="Run on GPU card instead of card=here")
    ap.add_argument("--sizes", default=DEFAULT_SIZES, help="Comma-separated sizes (e.g. 8K,32K,128K)")
    ap.add_argument("--beam", type=int, default=0, help="Beam width for athena say (0 = greedy)")
    ap.add_argument("--timeout", type=int, default=300, help="Per-CLI timeout in seconds")
    ap.add_argument("--out", default=None, help="Optional JSON output path")
    args = ap.parse_args(argv)

    if not os.path.isfile(args.bin):
        print(f"error: binary not found: {args.bin}", file=sys.stderr)
        return 1

    t0 = time.monotonic()
    size_specs = [(tok.strip(), parse_size(tok)) for tok in args.sizes.split(",") if tok.strip()]
    splits = CBP.build_table_splits()
    dyck_tr, _ = CBP.build_dyck_cases()
    code_cases = CBP.build_def_and_trace_cases()
    elf_blob = build_elf_stub_bytes()
    cli = CBP.AthenaCLI(args.bin, use_card=args.card, beam=args.beam, timeout=args.timeout)

    sen_iso = check_sensory_isolation(cli)
    rungs = []
    for label, n_bytes in size_specs:
        rungs.append(eval_rung(cli, label, n_bytes, splits, dyck_tr, code_cases, elf_blob))

    report = {
        "panel": "grokking_lab",
        "version": "v4.b2",
        "binary": cli.binary,
        "card_mode": "card" if cli.use_card else "card=here",
        "beam": cli.beam,
        "elapsed_s": round(time.monotonic() - t0, 3),
        "elf_stub_len": len(elf_blob),
        "elf_stub_sha256": hashlib.sha256(elf_blob).hexdigest()[:16],
        "sensory_isolation": sen_iso,
        "rungs": rungs,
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
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
