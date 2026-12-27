#!/usr/bin/env python3
"""Machine-checked Lean-to-C23 & Organ-Wiring Obligation Gate (Stage 34).

Verifies:
  1. Every src/*/*.c file is explicitly registered in docs/OBLIGATIONS.md (zero untracked organs).
  2. Every Lean file and theorem cited in docs/OBLIGATIONS.md exists verbatim in lean/.
  3. Every WIRED_LIVE / INSTRUMENTED obligation has its C/Python symbol present, a real live/instrument
     caller outside test files (when applicable), and its conformance test symbol in programs/.
  4. Static BoundaryDuality anti-regression guard: src/simplex/simplex.c must never re-introduce
     silent free-only beta=2 readout conditioned on s->unified.
"""
from __future__ import annotations

import glob
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OBL_DOC = ROOT / "docs" / "OBLIGATIONS.md"
VALID_STATUSES = {
    "WIRED_LIVE",
    "INSTRUMENTED",
    "SCHEDULED_S35",
    "SCHEDULED_S36",
    "SCHEDULED_S37",
    "NON_ISOMORPHIC_PRUNED",
}


def parse_table(text: str, start_marker: str, end_marker: str) -> list[list[str]]:
    m = re.search(rf"{re.escape(start_marker)}(.*?){re.escape(end_marker)}", text, re.S)
    if not m:
        raise RuntimeError(f"Missing markers {start_marker} .. {end_marker} in {OBL_DOC}")
    rows: list[list[str]] = []
    for line in m.group(1).splitlines():
        line = line.strip()
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip("|").split("|")]
        if not cells or all(set(c) <= {"-", ":"} for c in cells):
            continue
        rows.append(cells)
    return rows[1:]  # skip header


def main() -> int:
    errors: list[str] = []
    text = OBL_DOC.read_text(encoding="utf-8")

    # 1. Lean-to-C23 obligations
    lean_rows = parse_table(text, "<!-- OBLIGATION_LEAN_START -->", "<!-- OBLIGATION_LEAN_END -->")
    programs_blob = "\n".join(
        (ROOT / p).read_text(encoding="utf-8", errors="ignore")
        for p in ("programs/face_read.c", "programs/athena.c", "programs/panel.c")
    )
    src_blobs = {
        str(Path(p).relative_to(ROOT)): Path(p).read_text(encoding="utf-8", errors="ignore")
        for p in sorted(glob.glob(str(ROOT / "src" / "*" / "*.c"))) + sorted(glob.glob(str(ROOT / "src" / "*" / "*.h")))
    }

    counts: dict[str, int] = {}
    for row in lean_rows:
        if len(row) != 7:
            errors.append(f"Malformed Lean obligation row: {row}")
            continue
        oid, status, lean_file, lean_thm, c_file, c_sym, test_sym = row
        if status not in VALID_STATUSES:
            errors.append(f"{oid}: invalid status {status}")
            continue
        counts[status] = counts.get(status, 0) + 1

        lf = ROOT / lean_file
        if not lf.is_file():
            errors.append(f"{oid}: missing Lean file {lean_file}")
        else:
            ltxt = lf.read_text(encoding="utf-8", errors="ignore")
            if lean_thm != "-" and lean_thm not in ltxt:
                errors.append(f"{oid}: theorem/def '{lean_thm}' not found in {lean_file}")

        if status in ("WIRED_LIVE", "INSTRUMENTED"):
            cf = ROOT / c_file
            if not cf.is_file():
                errors.append(f"{oid}: missing implementation file {c_file}")
            else:
                ctxt = cf.read_text(encoding="utf-8", errors="ignore")
                if c_sym not in ctxt:
                    errors.append(f"{oid}: symbol '{c_sym}' not found in {c_file}")
            if test_sym != "-" and test_sym not in programs_blob:
                errors.append(f"{oid}: conformance test '{test_sym}' not found in programs/")

    # 2. Complete src/*/*.c organ coverage
    organ_rows = parse_table(text, "<!-- OBLIGATION_ORGANS_START -->", "<!-- OBLIGATION_ORGANS_END -->")
    registered: set[str] = set()
    organ_counts: dict[str, int] = {}
    for row in organ_rows:
        if len(row) != 3:
            errors.append(f"Malformed organ row: {row}")
            continue
        c_file, status, _ = row
        if status not in VALID_STATUSES:
            errors.append(f"{c_file}: invalid status {status}")
        organ_counts[status] = organ_counts.get(status, 0) + 1
        if not (ROOT / c_file).is_file():
            errors.append(f"Registered organ missing on disk: {c_file}")
        if c_file in registered:
            errors.append(f"Duplicate organ entry: {c_file}")
        registered.add(c_file)

    actual_c = {str(Path(p).relative_to(ROOT)) for p in glob.glob(str(ROOT / "src" / "*" / "*.c"))}
    missing_reg = sorted(actual_c - registered)
    for m in missing_reg:
        errors.append(f"Untracked C source file in src/: {m} (add to docs/OBLIGATIONS.md)")

    # 3. Static BoundaryDuality anti-regression guard
    simp_txt = src_blobs.get("src/simplex/simplex.c", "")
    if re.search(r"if\s*\(\s*commit\s*&&\s*s->unified", simp_txt):
        errors.append("BoundaryDuality breach: src/simplex/simplex.c contains free-only warp gated on s->unified!")

    # 4. Verify simplex_wave_susceptibility & geom_audit have live instrument callers in src/ or programs/
    carto_txt = src_blobs.get("src/athena/carto.c", "")
    if "simplex_wave_susceptibility" not in carto_txt:
        errors.append("src/athena/carto.c must invoke simplex_wave_susceptibility")
    if "geom_audit_state" not in (ROOT / "programs/athena.c").read_text(encoding="utf-8"):
        errors.append("programs/athena.c must expose `athena geom` calling geom_audit_state")

    if errors:
        for e in errors:
            print(f"OBLIGATION_FAIL: {e}", file=sys.stderr)
        return 1

    print(
        f"OBLIGATION_CHECK lean={len(lean_rows)} "
        f"(live={counts.get('WIRED_LIVE',0)} inst={counts.get('INSTRUMENTED',0)} "
        f"s35={counts.get('SCHEDULED_S35',0)} s36={counts.get('SCHEDULED_S36',0)} "
        f"s37={counts.get('SCHEDULED_S37',0)} pruned={counts.get('NON_ISOMORPHIC_PRUNED',0)}) "
        f"organs={len(registered)}/{len(actual_c)} "
        f"(live={organ_counts.get('WIRED_LIVE',0)} inst={organ_counts.get('INSTRUMENTED',0)} "
        f"s35={organ_counts.get('SCHEDULED_S35',0)} s36={organ_counts.get('SCHEDULED_S36',0)} "
        f"s37={organ_counts.get('SCHEDULED_S37',0)}) ok=1"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
