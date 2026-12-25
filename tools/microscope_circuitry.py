#!/usr/bin/env python3
"""Instrument 3 — Topological Hub Pooling-Loss, Cross-Domain Splice, and Mouth-Arc Dissector.

Read-only microscopy tool (zero GPU, < 100 MB RAM) grounded in:
  - ReturnScales.hidden / AdaptiveBandwidthCascade.hub_fission_recovers_jsd
  - GenerativeFlock.flock_mutual_loss_pythagorean
  - Simplex resolve() durations() vs release_text() diagnostics

Measures on any Athena checkpoint (`ask.err`, `ask.tsv`, `writes.txt`):
  1. Exact Hub Pooling Loss H(v) = sum_c P(c|v) D_KL(p(.|v,c) || p(.|v)) across
     domains for every 1-byte and 2-byte boundary hub, separating universal
     highways (low H) from leaky domain walls (high total bits P(v)*H(v)).
  2. Cross-Domain Splice Forensics on Athena's actual free writes (`writes.txt`):
     code/XML/identifier intrusions inside non-code domains, exact trigger bytes
     immediately preceding each intrusion, and post-intrusion cascade persistence.
  3. Mouth-Arc Distortion Forensics (`arc - w_flow` from `gauge choices=`):
     stratified by flow probability band, structural role, and continuation byte
     offset (testing whether `durations()` crushes non-top-1 symbols when
     `release_text()` / `Locale` stake is low).

Usage:
  python3 tools/microscope_circuitry.py CKPT_DIR [--top 20]
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import math
from pathlib import Path
import re
import sys

TOOLS_DIR = Path(__file__).resolve().parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from microscope_calculus import byte_role, load_checkpoint, writing_bits, WAVE  # noqa: E402

NON_CODE_DOMAINS = {"prose", "books", "world", "fresh", "math", "dialogue", "wiki", "science", "theory", "transcript"}

# Precise detectors for code/markup/API identifier intrusions inside prose/math/books
INTRUSION_PATTERNS = [
    ("camelCase", re.compile(r"\b[a-z]{2,}[A-Z][a-zA-Z0-9]{2,}\b")),
    ("snake_id", re.compile(r"\b[a-zA-Z]{2,}_[a-zA-Z0-9_]{2,}\b")),
    ("xml_attr", re.compile(r'[a-zA-Z_][a-zA-Z0-9_-]*="[^"\n]{0,40}"')),
    ("xml_tag", re.compile(r"</?[a-zA-Z][a-zA-Z0-9_-]{1,24}[\s/>]")),
    ("code_kw", re.compile(r"(?:^|\n)\s*(?:import |from [a-zA-Z_]+ import |def |class |#include|function |return |const |var |public |private )")),
    ("code_op", re.compile(r"(?:->|::|\(\);|\[\]|==|!=|\bstd::|\bnull\b|\bnullptr\b)")),
]


def fmt_bytes(bs: bytes) -> str:
    return repr(bs.decode("latin1"))[1:-1]


def analyze_hub_pooling_loss(ckpt: dict, top_k: int) -> None:
    """Compute exact empirical Hub Pooling Loss H(v) across domains on ground-truth ref streams."""
    refs = ckpt["refs"]
    flows = ckpt["flows"]
    # Collect domain-labeled byte transitions (1-byte hub v -> next byte y, and 2-byte hub)
    # Use specific domain tags (exclude catch-all 'world'/'fresh' from domain-separation H so
    # classes represent clean distinct genres: code, math, books, wiki, science, dialogue, logic,
    # theory, transcript, acts, harness).
    CLEAN_DOMS = {"code", "math", "books", "wiki", "science", "dialogue", "logic", "theory", "transcript", "acts", "harness"}

    for order in (1, 2):
        # counts[hub][dom][next_byte]
        counts: dict[bytes, dict[str, Counter]] = defaultdict(lambda: defaultdict(Counter))
        hub_total: Counter = Counter()
        total_trans = 0
        for key in flows:
            dom = key.partition(":")[0]
            if dom not in CLEAN_DOMS:
                continue
            ref = refs.get(key)
            if not ref or len(ref) <= order:
                continue
            for i in range(order, len(ref)):
                hub = ref[i - order : i]
                nxt = ref[i]
                counts[hub][dom][nxt] += 1
                hub_total[hub] += 1
                total_trans += 1

        rows = []
        for hub, dmap in counts.items():
            n_tot = hub_total[hub]
            if n_tot < (40 if order == 1 else 25):
                continue
            # Pooled distribution p(.|v)
            pooled = Counter()
            for c in dmap.values():
                pooled.update(c)
            # Exact JSD / ReturnScales.hidden = sum_d P(d|v) sum_y P(y|v,d) log2(P(y|v,d)/P(y|v))
            jsd_bits = 0.0
            for dom, c in dmap.items():
                nd = sum(c.values())
                if nd == 0:
                    continue
                pd = nd / n_tot
                kl = 0.0
                for y, cy in c.items():
                    pyd = cy / nd
                    py = pooled[y] / n_tot
                    kl += pyd * math.log2(pyd / py)
                jsd_bits += pd * kl
            # Total weighted bits lost across corpus = (n_tot / total_trans) * jsd_bits
            weighted_mb = 1000.0 * (n_tot / total_trans) * jsd_bits
            # Count active domains with >= 5 occurrences
            n_doms = sum(1 for c in dmap.values() if sum(c.values()) >= 5)
            # Top 2 domains by share
            top_d = sorted(((sum(c.values()), d) for d, c in dmap.items()), reverse=True)[:3]
            d_str = ",".join(f"{d}:{100*cnt//n_tot}%" for cnt, d in top_d)
            rows.append((weighted_mb, jsd_bits, n_tot, n_doms, hub, d_str))

        rows.sort(reverse=True)
        tot_leak_mb = sum(r[0] for r in rows)
        print(f"\n=== INSTRUMENT 3A: ORDER-{order} HUB POOLING LOSS H(v) ACROSS {len(CLEAN_DOMS)} CLEAN DOMAINS ===")
        print(f"Total transitions: {total_trans:,} | Total pooled JSD loss across frequent hubs: {tot_leak_mb:.1f} millibits/B")
        print(f"{'Hub':<10} {'Count':>6} {'Doms':>4} {'H(v) bits':>10} {'Weighted mb/B':>14} {'Top Domain Shares'}")
        for wmb, jsd, cnt, nd, hub, dstr in rows[:top_k]:
            print(f"{fmt_bytes(hub):<10} {cnt:>6d} {nd:>4d} {jsd:>10.3f} {wmb:>14.2f}  {dstr}")

        # Also show the cleanest UNIVERSAL HIGHWAYS (highest count with lowest H(v))
        highways = [r for r in rows if r[2] >= (150 if order == 1 else 60)]
        highways.sort(key=lambda r: r[1])
        print(f"--- Cleanest Order-{order} Universal Highways (low H(v) -> keep fused) ---")
        for wmb, jsd, cnt, nd, hub, dstr in highways[:6]:
            print(f"  {fmt_bytes(hub):<10} n={cnt:<5d} doms={nd:<2d} H(v)={jsd:.3f} bits  ({dstr})")


def parse_writes_txt(path: Path) -> list[tuple[str, str, str]]:
    """Parse writes.txt into (key, prompt, athena_write)."""
    txt = path.read_text(encoding="utf-8", errors="replace")
    blocks = re.split(r"\n(?=[a-z0-9_]+:\d+ \(\d+ bytes,)", txt)
    out = []
    for blk in blocks:
        m = re.match(r"^([a-z0-9_]+:\d+) \(", blk)
        if not m:
            continue
        key = m.group(1)
        # Extract Prompt and Athena sections
        parts = re.split(r"\n(Prompt|Athena|Reference)\n", blk)
        prompt = athena = ""
        for i in range(1, len(parts) - 1, 2):
            if parts[i] == "Prompt":
                prompt = parts[i + 1]
            elif parts[i] == "Athena":
                athena = parts[i + 1]
        out.append((key, prompt, athena))
    return out


def analyze_splices(folder: Path) -> None:
    wpath = folder / "writes.txt"
    if not wpath.exists():
        print(f"\n[skip] {wpath} not found")
        return
    writes = parse_writes_txt(wpath)
    by_dom = defaultdict(lambda: {"rows": 0, "intruded_rows": 0, "hits": 0, "by_kind": Counter()})
    trigger_1 = Counter()
    trigger_2 = Counter()
    first_pos_ratios = []
    cascade_pairs = []  # (hits_before_first, hits_after_first_half)
    examples = []

    for key, prompt, text in writes:
        dom = key.partition(":")[0]
        if dom not in NON_CODE_DOMAINS:
            continue
        d = by_dom[dom]
        d["rows"] += 1
        hits = []
        for pname, pat in INTRUSION_PATTERNS:
            for m in pat.finditer(text):
                hits.append((m.start(), m.end(), pname, m.group(0)))
        hits.sort()
        # Deduplicate overlapping hits
        dedup = []
        last_end = -1
        for h in hits:
            if h[0] >= last_end:
                dedup.append(h)
                last_end = h[1]
        if dedup:
            d["intruded_rows"] += 1
            d["hits"] += len(dedup)
            first_pos_ratios.append(dedup[0][0] / max(1, len(text)))
            # Measure cascade density before vs after first intrusion
            first_idx = dedup[0][0]
            rem = max(1, len(text) - first_idx)
            cascade_pairs.append((len(dedup), rem))
            for st, en, pname, tok in dedup:
                d["by_kind"][pname] += 1
                pre1 = text[st - 1 : st] if st >= 1 else "<BOS>"
                pre2 = text[max(0, st - 2) : st] if st >= 1 else "<BOS>"
                trigger_1[pre1] += 1
                trigger_2[pre2] += 1
            if len(examples) < 10:
                st, en, pname, tok = dedup[0]
                ctx = text[max(0, st - 24) : min(len(text), en + 20)].replace("\n", "\\n")
                examples.append((key, pname, repr(text[max(0, st - 2) : st]), ctx))

    print("\n=== INSTRUMENT 3B: CROSS-DOMAIN SPLICE FORENSICS (NON-CODE FREE WRITES) ===")
    tot_r = sum(v["rows"] for v in by_dom.values())
    tot_ir = sum(v["intruded_rows"] for v in by_dom.values())
    tot_h = sum(v["hits"] for v in by_dom.values())
    print(f"Non-code writes with >=1 code/markup intrusion: {tot_ir}/{tot_r} ({100*tot_ir/max(1,tot_r):.1f}%), total hits={tot_h}")
    if first_pos_ratios:
        avg_hits_when_hit = tot_h / tot_ir
        print(f"Mean hits per intruded write: {avg_hits_when_hit:.2f} | Mean first-intrusion offset: {100*sum(first_pos_ratios)/len(first_pos_ratios):.1f}% of write")
    print(f"{'Domain':<12} {'Intruded':>10} {'Rate':>7} {'Hits':>6} {'Breakdown'}")
    for dom in sorted(by_dom):
        v = by_dom[dom]
        bd = ", ".join(f"{k}:{c}" for k, c in v["by_kind"].most_common(4))
        print(f"{dom:<12} {v['intruded_rows']:>4d}/{v['rows']:<5d} {100*v['intruded_rows']/max(1,v['rows']):>6.1f}% {v['hits']:>6d}  {bd}")

    print("--- Exact Trigger Characters Immediately Preceding Splice Intrusions ---")
    print("  1-char:", ", ".join(f"{repr(k)}:{v} ({100*v/max(1,tot_h):.1f}%)" for k, v in trigger_1.most_common(8)))
    print("  2-char:", ", ".join(f"{repr(k)}:{v}" for k, v in trigger_2.most_common(10)))
    print("--- Sample First Splices ---")
    for key, pname, pre, ctx in examples[:8]:
        print(f"  {key:<12} [{pname:<9}] pre={pre:<6}  {ctx}")


def analyze_mouth_arc(ckpt: dict) -> None:
    """Dissect arc_h - w_flow by flow probability band, structural role, and byte position."""
    choices = ckpt["choices"]
    refs = ckpt["refs"]

    # 1. By flow probability band (f / 2^32) -> directly tests durations() squaring distortion!
    bands = [
        ("p >= 0.50 (dominant)", 0.50, 1.01),
        ("0.25 <= p < 0.50", 0.25, 0.50),
        ("0.10 <= p < 0.25", 0.10, 0.25),
        ("0.02 <= p < 0.10", 0.02, 0.10),
        ("0.002 <= p < 0.02", 0.002, 0.02),
        ("p < 0.002 (tail)", 0.0, 0.002),
    ]
    b_acc = {lbl: [0, 0.0, 0.0, 0] for lbl, _, _ in bands}

    # 2. By position in reply (does release_text() reduce distortion as observations grow?)
    pos_bins = [(0, 16), (16, 64), (64, 160), (160, 320), (320, 600)]
    p_acc = {pb: [0, 0.0, 0.0, 0, 0.0, 0.0] for pb in pos_bins}  # all n,w,a + punct n,w,a

    # 3. Specific punctuation characters with largest mouth tax
    punct_chars = defaultdict(lambda: [0, 0.0, 0.0])

    for key, cvals in choices.items():
        ref = refs.get(key)
        has_ref = ref is not None and len(ref) == len(cvals)
        for i, (x, y) in enumerate(cvals):
            p = x / WAVE
            wh = writing_bits(x)
            ah = writing_bits(y)
            for lbl, lo, hi in bands:
                if lo <= p < hi:
                    st = b_acc[lbl]
                    st[0] += 1
                    st[1] += wh
                    st[2] += ah
                    if ah > wh:
                        st[3] += 1
                    break
            role = byte_role(ref, i) if has_ref else ""
            for lo, hi in pos_bins:
                if lo <= i < hi:
                    ps = p_acc[(lo, hi)]
                    ps[0] += 1
                    ps[1] += wh
                    ps[2] += ah
                    if role in ("punct_op", "digit"):
                        ps[3] += 1
                        ps[4] += wh
                        ps[5] += ah
                    break
            if has_ref and role in ("punct_op", "digit", "whitespace"):
                ch = chr(ref[i])
                pc = punct_chars[ch]
                pc[0] += 1
                pc[1] += wh
                pc[2] += ah

    print("\n=== INSTRUMENT 3C: MOUTH-ARC DISTORTION (arc_h - w_flow) — TESTING durations() WARP ===")
    print(f"{'Flow Prob Band':<22} {'Bytes':>7} {'w_flow':>7} {'arc_h':>7} {'arc-w':>8} {'worsened%':>10}")
    for lbl, _, _ in bands:
        n, sw, sa, worse = b_acc[lbl]
        if not n:
            continue
        mw, ma = sw / n, sa / n
        print(f"{lbl:<22} {n:>7d} {mw:>7.3f} {ma:>7.3f} {ma - mw:>+8.3f} {100*worse/n:>9.1f}%")

    print("\n--- Mouth-Arc Tax vs Position in Continuation (testing release_text / Locale onset) ---")
    print(f"{'Pos range':<12} {'All B':>7} {'all(a-w)':>9} {'Punct/Dig B':>11} {'pd(a-w)':>9}")
    for lo, hi in pos_bins:
        n, sw, sa, pn, psw, psa = p_acc[(lo, hi)]
        if not n:
            continue
        print(
            f"[{lo:>3d},{hi:>3d})    {n:>7d} {(sa-sw)/n:>+9.3f} {pn:>11d} "
            f"{((psa-psw)/pn if pn else 0.0):>+9.3f}"
        )

    print("\n--- Top Taxed vs Sharpened Characters (n >= 50) ---")
    scored = []
    for ch, (n, sw, sa) in punct_chars.items():
        if n >= 50:
            scored.append(((sa - sw) / n, n, sw / n, sa / n, ch))
    scored.sort(reverse=True)
    print("  Most taxed (arc > w_flow):   ", ", ".join(f"{repr(ch)}:{d:+.2f}b(n={n})" for d, n, _, _, ch in scored[:10]))
    print("  Most sharpened (arc < w_flow):", ", ".join(f"{repr(ch)}:{d:+.2f}b(n={n})" for d, n, _, _, ch in scored[-6:]))


def main() -> None:
    ap = argparse.ArgumentParser(description="Instrument 3: Hub Pooling-Loss, Splice, and Mouth-Arc Dissector")
    ap.add_argument("dir", help="Checkpoint directory containing ask.err, ask.tsv, writes.txt")
    ap.add_argument("--top", type=int, default=15, help="Top-K leaky hubs per order")
    args = ap.parse_args()

    folder = Path(args.dir)
    ckpt = load_checkpoint(folder)
    analyze_hub_pooling_loss(ckpt, args.top)
    analyze_splices(folder)
    analyze_mouth_arc(ckpt)


if __name__ == "__main__":
    main()
