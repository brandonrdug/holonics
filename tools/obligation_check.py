#!/usr/bin/env python3
"""Lean-to-C23 & Organ-Wiring Obligation Gate (function-level BFS from production roots)."""
from __future__ import annotations
import glob, re, sys
from pathlib import Path

ROOT, OBL_DOC = Path(__file__).resolve().parent.parent, Path(__file__).resolve().parent.parent / "docs" / "OBLIGATIONS.md"
PROD_ROOTS = ("programs/athena.c", "programs/panel.c")
VALID_STATUSES = {
    "WIRED_LIVE", "MULTIMODAL_LIVE", "INSTRUMENTED", "LAB_ONLY", "DORMANT_OR_WRITE_ONLY",
    "SCHEDULED_S35", "SCHEDULED_S36", "SCHEDULED_S37", "SCHEDULED_S40", "SCHEDULED_E2", "NON_ISOMORPHIC_PRUNED",
}
_ID_RE = re.compile(r"\b[A-Za-z_][A-Za-z0-9_]*\b")
_CMT_RE = re.compile(r"//[^\n]*|/\*.*?\*/", re.S)
_STR_RE = re.compile(r'"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'')
_FN_RE = re.compile(
    r"(?m)^(?!(?:typedef|struct|enum|union|return|if|for|while|switch|else|#)\b)"
    r"((?:static\s+)?(?:inline\s+)?[A-Za-z_][A-Za-z0-9_\s\*]*?)\b([A-Za-z_][A-Za-z0-9_]*)\s*\([^;{]*\)\s*\{"
)
_VAR_RE = re.compile(r"(?m)^(?:static\s+)?const\s+CardLane\s+([A-Za-z_][A-Za-z0-9_]*)\s*\[")


def strip_comments(src: str) -> str:
    return _CMT_RE.sub(" ", src)


def extract_functions(clean_src: str) -> list[tuple[str, bool, set[str]]]:
    masked, out = _STR_RE.sub(" ", clean_src), []
    n = len(masked)
    for m in _FN_RE.finditer(masked):
        prefix, name = m.group(1), m.group(2)
        if name in ("if", "for", "while", "switch", "sizeof", "alignof", "typeof"): continue
        i, depth = m.end(), 1
        while i < n and depth > 0:
            depth += 1 if masked[i] == "{" else (-1 if masked[i] == "}" else 0); i += 1
        out.append((name, bool(re.search(r"\bstatic\b", prefix)), set(_ID_RE.findall(masked[m.start():i]))))
    for m in _VAR_RE.finditer(masked):
        end = masked.find(";", m.end())
        out.append((m.group(1), "static" in m.group(0), set(_ID_RE.findall(masked[m.start():end if end != -1 else m.end()]))))
    return out


def parse_table(text: str, start_m: str, end_m: str) -> list[list[str]]:
    m = re.search(rf"{re.escape(start_m)}(.*?){re.escape(end_m)}", text, re.S)
    if not m: raise RuntimeError(f"Missing markers {start_m} .. {end_m}")
    rows = [[c.strip() for c in s.strip("|").split("|")] for line in m.group(1).splitlines() if (s := line.strip()).startswith("|")]
    return [r for r in rows if r and not all(set(c) <= {"-", ":"} for c in r)][1:]


def compute_prod_reachability(src_clean: dict[str, str]):
    fn_toks, fstat, gown, fexp, inl = {}, {}, {}, {}, {}
    for rel, body in src_clean.items():
        if rel.startswith("src/") and rel.endswith(".c"): fexp[rel] = set()
        for name, is_st, toks in extract_functions(body):
            key = (rel, name); fn_toks[key] = toks
            if rel.endswith(".h"): inl.setdefault(name, []).append(key)
            elif is_st: fstat.setdefault(rel, {})[name] = key
            elif rel.startswith("src/"): gown.setdefault(name, key); fexp.setdefault(rel, set()).add(name)
    vis = {k for k in fn_toks if k[0] in PROD_ROOTS}
    q = list(vis)
    while q:
        cf, fn = q.pop(0); smap = fstat.get(cf, {})
        for tok in fn_toks.get((cf, fn), ()):
            nxt = smap.get(tok) or gown.get(tok)
            if nxt and nxt not in vis: vis.add(nxt); q.append(nxt)
            for hk in inl.get(tok, ()):
                if hk not in vis: vis.add(hk); q.append(hk)
    return {f for f, _ in vis}, vis, fexp, fn_toks


def main() -> int:
    errors, text = [], OBL_DOC.read_text(encoding="utf-8")
    pblob = "\n".join((ROOT / p).read_text(encoding="utf-8", errors="ignore") for p in ("programs/face_read.c", "programs/athena.c", "programs/panel.c"))
    all_f = sorted(glob.glob(str(ROOT / "src/*/*.c"))) + sorted(glob.glob(str(ROOT / "src/*/*.h"))) + [str(ROOT / p) for p in PROD_ROOTS]
    blobs = {str(Path(p).relative_to(ROOT)): Path(p).read_text(encoding="utf-8", errors="ignore") for p in all_f}
    clean = {k: strip_comments(v) for k, v in blobs.items()}
    preach, pfns, fexp, ftoks = compute_prod_reachability(clean)
    pfn_names = {fn for _, fn in pfns}
    ptoks = set().union(*(ftoks.get(fk, set()) for fk in pfns)) if pfns else set()

    lean_rows = parse_table(text, "<!-- OBLIGATION_LEAN_START -->", "<!-- OBLIGATION_LEAN_END -->")
    cnt: dict[str, int] = {}
    for row in lean_rows:
        if len(row) != 7: errors.append(f"Malformed Lean row: {row}"); continue
        oid, st, lf, lthm, cf, csym, tsym = row
        if st not in VALID_STATUSES: errors.append(f"{oid}: invalid status {st}"); continue
        cnt[st] = cnt.get(st, 0) + 1
        lp = ROOT / lf
        if not lp.is_file(): errors.append(f"{oid}: missing Lean file {lf}")
        elif lthm != "-" and lthm not in lp.read_text(encoding="utf-8", errors="ignore"): errors.append(f"{oid}: theorem '{lthm}' missing in {lf}")
        if st in ("WIRED_LIVE", "MULTIMODAL_LIVE", "INSTRUMENTED"):
            cp = ROOT / cf
            if not cp.is_file(): errors.append(f"{oid}: missing C file {cf}")
            elif csym not in cp.read_text(encoding="utf-8", errors="ignore"): errors.append(f"{oid}: symbol '{csym}' missing in {cf}")
            if tsym != "-" and tsym not in pblob: errors.append(f"{oid}: test '{tsym}' missing in programs/")
            if st in ("WIRED_LIVE", "MULTIMODAL_LIVE") and (cf not in preach or (csym not in pfn_names and csym not in ptoks)):
                errors.append(f"{oid}: claimed {st} but '{csym}' in {cf} is not production-reachable")

    org_rows, reg, ocnt = parse_table(text, "<!-- OBLIGATION_ORGANS_START -->", "<!-- OBLIGATION_ORGANS_END -->"), set(), {}
    for row in org_rows:
        if len(row) != 3: errors.append(f"Malformed organ row: {row}"); continue
        cf, st, _ = row
        if st not in VALID_STATUSES: errors.append(f"{cf}: invalid status {st}")
        ocnt[st] = ocnt.get(st, 0) + 1
        if not (ROOT / cf).is_file(): errors.append(f"Missing organ: {cf}")
        if cf in reg: errors.append(f"Duplicate organ: {cf}")
        reg.add(cf)
        if st in ("WIRED_LIVE", "MULTIMODAL_LIVE") and cf not in preach:
            errors.append(f"{cf}: claimed {st} but unreachable from production (exports={sorted(fexp.get(cf, ()))[:3]})")
    actual_c = {str(Path(p).relative_to(ROOT)) for p in glob.glob(str(ROOT / "src/*/*.c"))}
    for m in sorted(actual_c - reg): errors.append(f"Untracked C file: {m}")
    if re.search(r"if\s*\(\s*commit\s*&&\s*s->unified", blobs.get("src/simplex/simplex.c", "")): errors.append("BoundaryDuality breach")
    if "simplex_wave_susceptibility" not in blobs.get("src/athena/carto.c", ""): errors.append("carto.c missing simplex_wave_susceptibility")
    if "geom_audit_state" not in (ROOT / "programs/athena.c").read_text(encoding="utf-8"): errors.append("athena.c missing geom_audit_state")
    if errors:
        for e in errors: print(f"OBLIGATION_FAIL: {e}", file=sys.stderr)
        return 1
    cr = len([f for f in preach if f.startswith("src/") and f.endswith(".c")])
    print(f"OBLIGATION_CHECK lean={len(lean_rows)} (live={cnt.get('WIRED_LIVE',0)} inst={cnt.get('INSTRUMENTED',0)} "
          f"s40={cnt.get('SCHEDULED_S40',0)} pruned={cnt.get('NON_ISOMORPHIC_PRUNED',0)}) "
          f"organs={len(reg)}/{len(actual_c)} (live={ocnt.get('WIRED_LIVE',0)} mm={ocnt.get('MULTIMODAL_LIVE',0)} "
          f"inst={ocnt.get('INSTRUMENTED',0)} s40={ocnt.get('SCHEDULED_S40',0)} lab={ocnt.get('LAB_ONLY',0)} "
          f"dorm={ocnt.get('DORMANT_OR_WRITE_ONLY',0)}) prod_reach={cr}/{len(actual_c)} prod_fns={len(pfns)} ok=1")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
