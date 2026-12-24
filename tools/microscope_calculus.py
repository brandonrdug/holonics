#!/usr/bin/env python3
"""Morphodynamic Microscopy & Fine-Sampled Calculus CLI for Athena.

Read-only dissection tool (zero GPU usage, < 100 MB RAM) implementing
Instruments 1, 2-lite, and 4 from the Morphodynamic Microscopy Suite over
saved checkpoint receipts (`ask.err`, `ask.tsv`) and live/completed job logs
(`jobs/*.out`).

Usage:
  python3 tools/microscope_calculus.py inspect CKPT_DIR [--shocks 10]
  python3 tools/microscope_calculus.py compare CKPT_1 CKPT_2 [CKPT_3 ...]
  python3 tools/microscope_calculus.py live RUN_DIR [--target-part 32]
"""
from __future__ import annotations

import argparse
from collections import defaultdict
import math
from pathlib import Path
import re
import sys

# Ensure sibling tools imports (athena_screen.unescape) work from repo root or tools/
TOOLS_DIR = Path(__file__).resolve().parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from athena_screen import unescape  # noqa: E402

WAVE = 1 << 32
ZERO_BITS = 33.0


def flow_bits(v: int) -> float:
    """Exact surprise in bits matching athena_progress/crossing_panel (33 bits on zero)."""
    if v <= 0:
        return ZERO_BITS
    if v >= WAVE:
        return 0.0
    return 32.0 - math.log2(v)


def writing_bits(w: int) -> float:
    """Proper smoothed writing cost matching athena_checkpoint.writing_cost."""
    if w <= 0:
        return 32.0
    if w >= WAVE:
        return 0.0
    num = (WAVE - 256) * w + WAVE
    return 64.0 - math.log2(num)


def byte_role(ref: bytes, i: int) -> str:
    b = ref[i]
    prev = ref[i - 1] if i > 0 else 32
    is_alpha = (65 <= b <= 90) or (97 <= b <= 122) or b == 95
    prev_alpha = (65 <= prev <= 90) or (97 <= prev <= 122) or prev == 95
    if is_alpha:
        return "word_start" if not prev_alpha else "word_inner"
    if b in (9, 10, 11, 12, 13, 32):
        return "whitespace"
    if 48 <= b <= 57:
        return "digit"
    if 33 <= b <= 126:
        return "punct_op"
    return "non_ascii"


def load_checkpoint(folder: Path) -> dict:
    """Load aligned hearing flows, writing choices (flow/arc), and unescaped reference bytes."""
    err_path = folder / "ask.err"
    tsv_path = folder / "ask.tsv"
    if not err_path.exists():
        raise FileNotFoundError(f"missing {err_path}")

    refs: dict[str, bytes] = {}
    if tsv_path.exists():
        for raw_line in tsv_path.read_bytes().splitlines():
            parts = raw_line.split(b"\t")
            if len(parts) == 4:
                key = parts[0].decode("ascii", "replace")
                refs[key] = unescape(parts[3])

    flows: dict[str, list[int]] = {}
    choices: dict[str, list[tuple[int, int]]] = {}
    for raw_line in err_path.read_bytes().splitlines():
        if raw_line.startswith(b"gauge flows="):
            toks = raw_line[len(b"gauge flows="):].split()
            if len(toks) >= 2:
                key = toks[0].decode("ascii", "replace")
                flows[key] = [int(t) for t in toks[1:]]
        elif raw_line.startswith(b"gauge choices="):
            toks = raw_line[len(b"gauge choices="):].split()
            if len(toks) >= 2:
                key = toks[0].decode("ascii", "replace")
                pairs = []
                for t in toks[1:]:
                    a, _, b = t.partition(b"/")
                    if b:
                        pairs.append((int(a), int(b)))
                choices[key] = pairs

    return {"dir": folder, "flows": flows, "choices": choices, "refs": refs}


def percentile(sorted_vals: list[float], q: float) -> float:
    if not sorted_vals:
        return 0.0
    idx = min(len(sorted_vals) - 1, max(0, int(q * len(sorted_vals))))
    return sorted_vals[idx]


def summarize_series(ckpt: dict) -> dict:
    flows = ckpt["flows"]
    choices = ckpt["choices"]
    refs = ckpt["refs"]

    all_h: list[float] = []
    all_wh: list[float] = []
    all_ah: list[float] = []
    lam_runs: list[int] = []
    burst_runs: list[int] = []
    win16_vars: list[float] = []

    ac_num = {1: 0.0, 2: 0.0, 4: 0.0}
    ac_den = {1: 0.0, 2: 0.0, 4: 0.0}
    abs_dh_gt4 = 0
    abs_ddh_gt8 = 0
    step_pairs = 0
    step_triples = 0

    zero_hear = 0
    zero_write = 0
    zero_arc = 0
    pos_lost = 0
    diss_fa: list[float] = []
    diss_wf: list[float] = []

    by_role: dict[str, dict] = defaultdict(
        lambda: {"h": [], "wh": [], "ah": [], "lost": 0}
    )
    by_dom: dict[str, dict] = defaultdict(
        lambda: {"h": [], "wh": [], "ah": [], "lost": 0}
    )
    shocks: list[tuple[float, str, int, int, str]] = []

    aligned_rows = 0
    for key, fvals in flows.items():
        dom = key.partition(":")[0]
        rh = [flow_bits(v) for v in fvals]
        cvals = choices.get(key)
        has_c = cvals is not None and len(cvals) == len(fvals)
        ref = refs.get(key)
        has_ref = ref is not None and len(ref) == len(fvals)
        if has_ref:
            aligned_rows += 1

        all_h.extend(rh)
        by_dom[dom]["h"].extend(rh)
        zero_hear += sum(1 for v in fvals if v == 0)

        # Laminar (<1.0 bit) and burst (>=3.0 bits) run-length morphology
        cur_lam = 0
        cur_burst = 0
        for h in rh:
            if h < 1.0:
                cur_lam += 1
            elif cur_lam:
                lam_runs.append(cur_lam)
                cur_lam = 0
            if h >= 3.0:
                cur_burst += 1
            elif cur_burst:
                burst_runs.append(cur_burst)
                cur_burst = 0
        if cur_lam:
            lam_runs.append(cur_lam)
        if cur_burst:
            burst_runs.append(cur_burst)

        # Discrete derivatives h', h''
        n = len(rh)
        for i in range(1, n):
            step_pairs += 1
            if abs(rh[i] - rh[i - 1]) > 4.0:
                abs_dh_gt4 += 1
        for i in range(1, n - 1):
            step_triples += 1
            if abs(rh[i + 1] - 2.0 * rh[i] + rh[i - 1]) > 8.0:
                abs_ddh_gt8 += 1

        # 16-byte sliding-window susceptibility I_16(t)
        if n >= 16:
            s = sum(rh[:16])
            s2 = sum(x * x for x in rh[:16])
            for i in range(16, n + 1):
                m = s / 16.0
                win16_vars.append(max(0.0, s2 / 16.0 - m * m))
                if i < n:
                    s += rh[i] - rh[i - 16]
                    s2 += rh[i] * rh[i] - rh[i - 16] * rh[i - 16]

        # Autocorrelation lags 1, 2, 4
        if n > 8:
            rm = sum(rh) / n
            denom = sum((x - rm) ** 2 for x in rh)
            for lag in (1, 2, 4):
                ac_num[lag] += sum((rh[i] - rm) * (rh[i + lag] - rm) for i in range(n - lag))
                ac_den[lag] += denom

        # Writing / arc divergence & structural roles
        if has_c:
            for i, (f, (x, y)) in enumerate(zip(fvals, cvals)):
                wh = writing_bits(x)
                ah = writing_bits(y)
                all_wh.append(wh)
                all_ah.append(ah)
                by_dom[dom]["wh"].append(wh)
                by_dom[dom]["ah"].append(ah)
                if x == 0:
                    zero_write += 1
                if y == 0:
                    zero_arc += 1
                if x > 0 and y == 0:
                    pos_lost += 1
                    by_dom[dom]["lost"] += 1
                if f > 0 and x > 0:
                    diss_wf.append(abs(math.log2(f / x)))
                if x > 0 and y > 0:
                    diss_fa.append(abs(math.log2(x / y)))
                if has_ref:
                    role = byte_role(ref, i)
                    by_role[role]["h"].append(rh[i])
                    by_role[role]["wh"].append(wh)
                    by_role[role]["ah"].append(ah)
                    if x > 0 and y == 0:
                        by_role[role]["lost"] += 1
        elif has_ref:
            for i in range(n):
                role = byte_role(ref, i)
                by_role[role]["h"].append(rh[i])

        if has_ref:
            for i, h in enumerate(rh):
                if h >= 10.0:
                    lo = max(0, i - 20)
                    hi = min(n, i + 12)
                    ctx = (
                        ref[lo:i].decode("utf-8", "replace")
                        + "【"
                        + ref[i : i + 1].decode("utf-8", "replace")
                        + "】"
                        + ref[i + 1 : hi].decode("utf-8", "replace")
                    ).replace("\n", "\\n").replace("\t", "\\t")
                    shocks.append((h, key, i, ref[i], ctx))

    N = len(all_h)
    mean_h = sum(all_h) / N if N else 0.0
    var_h = sum((x - mean_h) ** 2 for x in all_h) / N if N else 0.0
    sh = sorted(all_h)
    w16 = sorted(win16_vars)
    lam1_n = sum(1 for x in all_h if x < 1.0)
    lam05_n = sum(1 for x in all_h if x < 0.5)
    crit4_n = sum(1 for x in all_h if x >= 4.0)
    shk8_n = sum(1 for x in all_h if x >= 8.0)
    tot_h = sum(all_h)
    lam1_ent = sum(x for x in all_h if x < 1.0)
    crit4_ent = sum(x for x in all_h if x >= 4.0)

    r3_bytes = sum(r for r in lam_runs if r >= 3)
    r5_bytes = sum(r for r in lam_runs if r >= 5)
    burst1_share = (
        100.0 * sum(1 for r in burst_runs if r == 1) / len(burst_runs)
        if burst_runs
        else 0.0
    )

    shocks.sort(reverse=True)
    return {
        "N": N,
        "rows": len(flows),
        "aligned_rows": aligned_rows,
        "mean_h": mean_h,
        "med_h": percentile(sh, 0.50),
        "var_h": var_h,
        "lam1_pct": 100.0 * lam1_n / N if N else 0.0,
        "lam05_pct": 100.0 * lam05_n / N if N else 0.0,
        "crit4_pct": 100.0 * crit4_n / N if N else 0.0,
        "shk8_pct": 100.0 * shk8_n / N if N else 0.0,
        "lam1_ent_pct": 100.0 * lam1_ent / tot_h if tot_h else 0.0,
        "crit4_ent_pct": 100.0 * crit4_ent / tot_h if tot_h else 0.0,
        "run3_pct": 100.0 * r3_bytes / N if N else 0.0,
        "run5_pct": 100.0 * r5_bytes / N if N else 0.0,
        "mean_run": sum(lam_runs) / len(lam_runs) if lam_runs else 0.0,
        "max_run": max(lam_runs) if lam_runs else 0,
        "burst1_pct": burst1_share,
        "dh_gt4_pct": 100.0 * abs_dh_gt4 / step_pairs if step_pairs else 0.0,
        "ddh_gt8_pct": 100.0 * abs_ddh_gt8 / step_triples if step_triples else 0.0,
        "w16_p10": percentile(w16, 0.10),
        "w16_p50": percentile(w16, 0.50),
        "w16_p90": percentile(w16, 0.90),
        "w16_p99": percentile(w16, 0.99),
        "rho": {lag: (ac_num[lag] / ac_den[lag] if ac_den[lag] else 0.0) for lag in (1, 2, 4)},
        "mean_wh": sum(all_wh) / len(all_wh) if all_wh else 0.0,
        "mean_ah": sum(all_ah) / len(all_ah) if all_ah else 0.0,
        "zero_hear": zero_hear,
        "zero_write": zero_write,
        "zero_arc": zero_arc,
        "pos_lost": pos_lost,
        "diss_wf_p90": percentile(sorted(diss_wf), 0.90),
        "diss_fa_p90": percentile(sorted(diss_fa), 0.90),
        "diss_fa_p99": percentile(sorted(diss_fa), 0.99),
        "by_role": by_role,
        "by_dom": by_dom,
        "shocks": shocks,
    }


def cmd_inspect(args: argparse.Namespace) -> None:
    ckpt = load_checkpoint(Path(args.dir))
    st = summarize_series(ckpt)
    dyn = st["w16_p99"] / st["w16_p10"] if st["w16_p10"] > 0 else 0.0

    print(f"=== MORPHODYNAMIC MICROSCOPE: {args.dir} ===")
    print(f"Rows: {st['rows']} (ref-aligned: {st['aligned_rows']}), Bytes: {st['N']:,}")
    print(
        f"Thermodynamics: mean_h={st['mean_h']:.3f} bits/B  med={st['med_h']:.3f}  "
        f"I(beta)=Var(h)={st['var_h']:.3f} bits^2  16B-I_w p10/p50/p90/p99="
        f"{st['w16_p10']:.2f}/{st['w16_p50']:.2f}/{st['w16_p90']:.2f}/{st['w16_p99']:.2f} "
        f"({dyn:.1f}x swing)"
    )
    print(
        f"Regimes: laminar(<1b)={st['lam1_pct']:.1f}% bytes carrying {st['lam1_ent_pct']:.1f}% entropy "
        f"(ultra<0.5b={st['lam05_pct']:.1f}%) | critical(>=4b)={st['crit4_pct']:.1f}% bytes carrying "
        f"{st['crit4_ent_pct']:.1f}% entropy (shocks>=8b={st['shk8_pct']:.1f}%)"
    )
    print(
        f"Ballistic headroom: run>=3B={st['run3_pct']:.1f}%  run>=5B={st['run5_pct']:.1f}%  "
        f"mean_run={st['mean_run']:.2f}B  max_run={st['max_run']}B  "
        f"rho(1,2,4)=({st['rho'][1]:.3f}, {st['rho'][2]:.3f}, {st['rho'][4]:.3f})"
    )
    print(
        f"Inflection spikes: single-byte bursts={st['burst1_pct']:.1f}%  "
        f"|h'|>4={st['dh_gt4_pct']:.1f}%  |h''|>8={st['ddh_gt8_pct']:.1f}%"
    )
    if st["mean_wh"] > 0:
        print(
            f"Flock / Mouth dissonance: hear={st['mean_h']:.3f}  write_flow={st['mean_wh']:.3f}  "
            f"issued_arc={st['mean_ah']:.3f}  |log2(f/x)|_p90={st['diss_wf_p90']:.3f}  "
            f"|log2(x/y)|_p90/p99={st['diss_fa_p90']:.3f}/{st['diss_fa_p99']:.3f}  "
            f"zeros(h/w/a)={st['zero_hear']}/{st['zero_write']}/{st['zero_arc']} pos_lost={st['pos_lost']}"
        )

    if st["by_role"]:
        print("\n--- Structural-Role Dissection ---")
        print(
            f"{'Role':<12} {'Count':>7} {'mean_h':>7} {'med_h':>7} {'I(var)':>7} "
            f"{'lam<1%':>7} {'crt>=4%':>8} {'w_flow':>7} {'arc_h':>7} {'arc-w':>7} {'lost':>5}"
        )
        for role in ("word_start", "word_inner", "whitespace", "digit", "punct_op", "non_ascii"):
            d = st["by_role"].get(role)
            if not d or not d["h"]:
                continue
            hs = d["h"]
            n = len(hs)
            m = sum(hs) / n
            v = sum((x - m) ** 2 for x in hs) / n
            med = percentile(sorted(hs), 0.50)
            l1 = 100.0 * sum(1 for x in hs if x < 1.0) / n
            c4 = 100.0 * sum(1 for x in hs if x >= 4.0) / n
            wh = sum(d["wh"]) / len(d["wh"]) if d["wh"] else 0.0
            ah = sum(d["ah"]) / len(d["ah"]) if d["ah"] else 0.0
            print(
                f"{role:<12} {n:>7d} {m:>7.3f} {med:>7.3f} {v:>7.2f} "
                f"{l1:>6.1f}% {c4:>7.1f}% {wh:>7.3f} {ah:>7.3f} {ah - wh:>+7.3f} {d['lost']:>5d}"
            )

    print("\n--- Per-Domain Thermodynamic Profile ---")
    print(
        f"{'Domain':<12} {'Bytes':>7} {'mean_h':>7} {'med_h':>7} {'I(var)':>7} "
        f"{'lam<1%':>7} {'crt>=4%':>8} {'w_flow':>7} {'arc_h':>7} {'arc-w':>7}"
    )
    for dom in sorted(st["by_dom"].keys()):
        d = st["by_dom"][dom]
        hs = d["h"]
        n = len(hs)
        m = sum(hs) / n
        v = sum((x - m) ** 2 for x in hs) / n
        med = percentile(sorted(hs), 0.50)
        l1 = 100.0 * sum(1 for x in hs if x < 1.0) / n
        c4 = 100.0 * sum(1 for x in hs if x >= 4.0) / n
        wh = sum(d["wh"]) / len(d["wh"]) if d["wh"] else 0.0
        ah = sum(d["ah"]) / len(d["ah"]) if d["ah"] else 0.0
        print(
            f"{dom:<12} {n:>7d} {m:>7.3f} {med:>7.3f} {v:>7.2f} "
            f"{l1:>6.1f}% {c4:>7.1f}% {wh:>7.3f} {ah:>7.3f} {ah - wh:>+7.3f}"
        )

    if args.shocks > 0 and st["shocks"]:
        print(f"\n--- Top {args.shocks} Phase-Boundary Shocks (h >= 10 bits) ---")
        for h, key, idx, bval, ctx in st["shocks"][: args.shocks]:
            print(f"  {h:6.2f}b  {key:<14} @{idx:<4d} 0x{bval:02x}  {ctx}")


def classify_phase(dh: float, di: float) -> str:
    if dh < -0.02 and di < -0.05:
        return "CRYSTALLIZE"
    if dh < -0.02 and di > 0.05:
        return "DIFFERENTIATE"
    if dh >= -0.02 and di > 0.05:
        return "PHASE-MIX!"
    if dh > 0.02:
        return "REGRESS!"
    return "STABLE"


def cmd_compare(args: argparse.Namespace) -> None:
    ckpts = []
    stats = []
    for d in args.dirs:
        p = Path(d)
        c = load_checkpoint(p)
        ckpts.append((p.parent.name + "/" + p.name, c))
        stats.append(summarize_series(c))

    print("=== CROSS-CHECKPOINT FINE-SAMPLED EVOLUTION ===")
    print(
        f"{'Checkpoint':<22} {'Bytes':>7} {'mean_h':>6} {'med_h':>6} {'I(var)':>6} "
        f"{'lam<1':>6} {'crt>=4':>6} {'run>=3':>6} {'run>=5':>6} {'rho1':>6} {'w_flow':>6} {'arc-w':>7}"
    )
    for (label, _), st in zip(ckpts, stats):
        print(
            f"{label:<22} {st['N']:>7d} {st['mean_h']:>6.3f} {st['med_h']:>6.3f} {st['var_h']:>6.3f} "
            f"{st['lam1_pct']:>5.1f}% {st['crit4_pct']:>5.1f}% {st['run3_pct']:>5.1f}% "
            f"{st['run5_pct']:>5.1f}% {st['rho'][1]:>6.3f} {st['mean_wh']:>6.3f} "
            f"{st['mean_ah'] - st['mean_wh']:>+7.3f}"
        )

    # First vs Last 2D Phase Portrait across domains
    first_lbl, c0 = ckpts[0]
    last_lbl, c1 = ckpts[-1]
    s0, s1 = stats[0], stats[-1]

    print(f"\n=== 2D PHASE PORTRAIT (dh, dI): {first_lbl} -> {last_lbl} ===")
    print(
        f"{'Domain':<12} {'Bytes':>6} | {'h0':>6} {'h1':>6} {'dh':>7} | "
        f"{'I0':>6} {'I1':>6} {'dI':>7} | {'Phase Diagnosis'}"
    )
    for dom in sorted(set(s0["by_dom"]) & set(s1["by_dom"])):
        h0s = s0["by_dom"][dom]["h"]
        h1s = s1["by_dom"][dom]["h"]
        m0 = sum(h0s) / len(h0s)
        m1 = sum(h1s) / len(h1s)
        v0 = sum((x - m0) ** 2 for x in h0s) / len(h0s)
        v1 = sum((x - m1) ** 2 for x in h1s) / len(h1s)
        dh, di = m1 - m0, v1 - v0
        print(
            f"{dom:<12} {len(h1s):>6d} | {m0:>6.3f} {m1:>6.3f} {dh:>+7.3f} | "
            f"{v0:>6.2f} {v1:>6.2f} {di:>+7.2f} | {classify_phase(dh, di)}"
        )

    # Stratified laminar-recoil vs shock-crystallization table
    buckets = [(0, 1), (1, 2), (2, 4), (4, 8), (8, 99)]
    b_stat = {b: [0, 0.0, 0.0, 0] for b in buckets}
    common_keys = sorted(set(c0["flows"]) & set(c1["flows"]))
    for key in common_keys:
        f0s, f1s = c0["flows"][key], c1["flows"][key]
        if len(f0s) != len(f1s):
            continue
        for f0, f1 in zip(f0s, f1s):
            h0, h1 = flow_bits(f0), flow_bits(f1)
            for lo, hi in buckets:
                if lo <= h0 < hi:
                    st_b = b_stat[(lo, hi)]
                    st_b[0] += 1
                    st_b[1] += h0
                    st_b[2] += h1
                    if h1 < h0:
                        st_b[3] += 1
                    break
    tot = sum(v[0] for v in b_stat.values())
    print(f"\n=== STRATIFIED REGIME MIGRATION (LAMINAR RECOIL VS SHOCK CRYSTALLIZATION) ===")
    print(
        f"{'Init bucket':<12} {'Bytes':>7} {'Share':>7} {'h0':>7} {'h1':>7} "
        f"{'delta':>8} {'improv%':>8} {'net_contrib':>12}"
    )
    for b in buckets:
        n, sh0, sh1, imp = b_stat[b]
        if not n:
            continue
        m0, m1 = sh0 / n, sh1 / n
        print(
            f"[{b[0]:>2d}, {b[1]:>2d})    {n:>7d} {100*n/tot:>6.1f}% {m0:>7.3f} {m1:>7.3f} "
            f"{m1 - m0:>+8.3f} {100*imp/n:>7.1f}% {(sh1 - sh0)/tot:>+12.4f}"
        )

    # Structural-role evolution if aligned
    if s0["by_role"] and s1["by_role"]:
        print(f"\n=== STRUCTURAL-ROLE EVOLUTION: {first_lbl} -> {last_lbl} ===")
        print(f"{'Role':<12} {'Bytes':>7} {'h0':>7} {'h1':>7} {'dh':>8} {'I0':>6} {'I1':>6} {'dI':>7}")
        for role in ("word_start", "word_inner", "whitespace", "digit", "punct_op", "non_ascii"):
            d0, d1 = s0["by_role"].get(role), s1["by_role"].get(role)
            if not d0 or not d1 or not d0["h"] or not d1["h"]:
                continue
            m0 = sum(d0["h"]) / len(d0["h"])
            m1 = sum(d1["h"]) / len(d1["h"])
            v0 = sum((x - m0) ** 2 for x in d0["h"]) / len(d0["h"])
            v1 = sum((x - m1) ** 2 for x in d1["h"]) / len(d1["h"])
            print(
                f"{role:<12} {len(d1['h']):>7d} {m0:>7.3f} {m1:>7.3f} {m1 - m0:>+8.3f} "
                f"{v0:>6.2f} {v1:>6.2f} {v1 - v0:>+7.2f}"
            )


def cmd_live(args: argparse.Namespace) -> None:
    run_dir = Path(args.run_dir)
    jobs_dir = run_dir / "jobs"
    outs = sorted(jobs_dir.glob("*hear*.out"))
    if not outs:
        raise FileNotFoundError(f"no *hear*.out files under {jobs_dir}")

    print(f"=== LIVE RUN TELEMETRY & SAWTOOTH MONITOR: {run_dir} ===")
    print(
        f"{'Part':<5} {'Prog':<9} {'Wall(s)':>7} {'KB/s':>6} {'L0_v(M)':>11} {'L1_v(M)':>10} "
        f"{'L0_EX(M)':>9} {'FreeG':>6} {'RSS_pk':>7} {'Cmp':>4}"
    )

    done_times: list[float] = []
    organ_series: list[tuple[int, dict[str, int]]] = []
    last_part = -1
    last_frac = 0.0

    for p in outs:
        txt = p.read_text(errors="replace")
        mp = re.search(r"-(\d+)-hear-", p.name)
        part = int(mp.group(1)) if mp else -1
        last_part = max(last_part, part)

        moments = re.findall(
            r"moment (\d+) of (\d+), vertices (\d+) and (\d+), the card's room free (\d+) MB, "
            r"the cores' memory (\d+) MB; laid MB: level 0 (\d+) (\d+)",
            txt,
        )
        compacts = re.findall(r"raised the cores' memory at most to (\d+) MB in (\d+) ms", txt)
        heard = re.search(
            r"heard .*? in (\d+) ms, (\d+) moments; state written; .*? cores' memory at most (\d+) MB",
            txt,
        )
        org_m = re.search(
            r"levels (\d+) MB .*? steps (\d+) MB .*? figures (\d+) MB .*? "
            r"comparisons (\d+) MB .*? binder (\d+) MB .*? causal (\d+) MB .*? membrane (\d+) MB",
            txt,
        )

        if heard:
            ms = int(heard.group(1))
            wall_s = ms / 1000.0
            kbps = (134217728 / 1024.0) / wall_s
            rss_pk = int(heard.group(3))
            done_times.append(wall_s + 22.0)  # include typical python/save/load overhead
            prog = "DONE"
            last_frac = 1.0
        else:
            wall_s = 0.0
            kbps = 0.0
            rss_pk = max((int(m[5]) for m in moments), default=0)
            if moments:
                cur_m, tot_m = int(moments[-1][0]), int(moments[-1][1])
                prog = f"{cur_m}/{tot_m}"
                last_frac = cur_m / tot_m
            else:
                prog = "INIT"
                last_frac = 0.0

        if moments:
            v0s = [int(m[2]) / 1e6 for m in moments]
            v1s = [int(m[3]) / 1e6 for m in moments]
            exs = [int(m[7]) for m in moments]
            frees = [int(m[4]) for m in moments]
            v0_str = f"{min(v0s):.1f}-{max(v0s):.1f}"
            v1_str = f"{min(v1s):.1f}-{max(v1s):.1f}"
            ex_str = f"{min(exs)}-{max(exs)}"
            free_str = f"{min(frees)/1024:.2f}G"
        else:
            v0_str = v1_str = ex_str = free_str = "-"

        print(
            f"{part:<5d} {prog:<9} {wall_s:>7.1f} {kbps:>6.1f} {v0_str:>11} {v1_str:>10} "
            f"{ex_str:>9} {free_str:>6} {rss_pk:>6d}M {len(compacts):>4d}"
        )

        if org_m:
            end_v0_m = re.search(r"level 0 (\d+) vertices", txt)
            end_v0 = int(end_v0_m.group(1)) / 1e6 if end_v0_m else 0.0
            organ_series.append(
                (
                    part,
                    end_v0,
                    {
                        "levels": int(org_m.group(1)),
                        "steps": int(org_m.group(2)),
                        "figures": int(org_m.group(3)),
                        "comparisons": int(org_m.group(4)),
                        "binder": int(org_m.group(5)),
                        "causal": int(org_m.group(6)),
                        "membrane": int(org_m.group(7)),
                    },
                )
            )

    if organ_series:
        print("\n--- Per-Organ State Trajectory (MB; recent delta separates asymptotes from sawtooth) ---")
        names = ["levels", "steps", "binder", "causal", "figures", "membrane", "comparisons"]
        hdr_parts = " ".join(f"p{pt:02d}".rjust(6) for pt, _, _ in organ_series[-6:])
        print(f"{'Organ':<12} {hdr_parts} {'Last_dMB':>9} {'Avg/part':>9}")
        p0, _, o0 = organ_series[0]
        p1, _, o1 = organ_series[-1]
        dp = max(1, p1 - p0)
        for name in names:
            vals = " ".join(f"{o[name]:6d}" for _, _, o in organ_series[-6:])
            last_d = (
                organ_series[-1][2][name] - organ_series[-2][2][name]
                if len(organ_series) >= 2
                else 0
            )
            avg_d = (o1[name] - o0[name]) / dp if p1 > p0 else 0.0
            print(f"{name:<12} {vals} {last_d:>+8d}M {avg_d:>+8.1f}M")
        tot_vals = " ".join(f"{sum(o.values()):6d}" for _, _, o in organ_series[-6:])
        v0_vals = " ".join(f"{v0:5.1f}M" for _, v0, _ in organ_series[-6:])
        print(f"{'TOTAL STATE':<12} {tot_vals}")
        print(f"{'L0 end_v':<12} {v0_vals}  (explains levels sawtooth)")

    if done_times:
        sec_per_part = sum(done_times) / len(done_times)
        rem_cur = max(0.0, 1.0 - last_frac)
        rem_to_16 = max(0.0, (16 - last_part) + rem_cur) if last_part <= 16 else 0.0
        rem_to_target = max(0.0, (args.target_part - last_part) + rem_cur)
        print(f"\nPace: {sec_per_part/60:.2f} min/part (incl. overhead)")
        if rem_to_16 > 0:
            print(f"ETA to p16 (hear only): ~{rem_to_16 * sec_per_part / 60:.0f} min (+ ~18 min panel)")
        print(f"ETA to p{args.target_part} (hear only): ~{rem_to_target * sec_per_part / 60:.0f} min (+ ~20 min panel)")


def main() -> None:
    ap = argparse.ArgumentParser(description="Athena Morphodynamic Microscopy CLI")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_ins = sub.add_parser("inspect", help="Dissect one checkpoint's fine-sampled calculus")
    p_ins.add_argument("dir", help="Checkpoint directory containing ask.err and ask.tsv")
    p_ins.add_argument("--shocks", type=int, default=8, help="Number of top >=10b shocks to show")
    p_ins.set_defaults(func=cmd_inspect)

    p_cmp = sub.add_parser("compare", help="Compare fine-sampled calculus across checkpoints")
    p_cmp.add_argument("dirs", nargs="+", help="Two or more checkpoint directories in order")
    p_cmp.set_defaults(func=cmd_compare)

    p_live = sub.add_parser("live", help="Monitor live/completed run sawtooth, organ growth, and ETA")
    p_live.add_argument("run_dir", help="Run directory containing jobs/")
    p_live.add_argument("--target-part", type=int, default=32, help="Target final part number")
    p_live.set_defaults(func=cmd_live)

    args = ap.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()
