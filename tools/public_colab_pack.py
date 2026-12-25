#!/usr/bin/env python3
"""Build a strictly-public multi-domain Athena training stream and held-out panel for Colab.

Privacy invariant: ONLY reads verified external public datasets
(`code`, `books`, `science`, `wikidata`, `web` from Common Corpus + public `gsm8k-test`
+ synthetic arithmetic & causal relations). Explicitly forbids private domains
(`dialogue`, `acts`, `harness`, `transcript`, `cv5_4g`, etc.).

Usage:
  python3 tools/public_colab_pack.py OUT_DIR [--mb 64]
"""
from __future__ import annotations

import argparse
import csv
import json
from pathlib import Path
import re
import sys

TOOLS_DIR = Path(__file__).resolve().parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from athena_curriculum import clean, escape  # noqa: E402

PUBLIC_DOMAINS = (
    ("books", 24),
    ("science", 22),
    ("code", 24),
    ("web", 14),
    ("wikidata", 8),
    ("synth", 8),
)
FORBIDDEN_SUBSTRINGS = ("dialogue", "acts", "harness", "private", "cv5_4g", "transcript")

NAMES_TRAIN = [
    "Nora", "Milo", "Tera", "Bryn", "Ciro", "Sila", "Veda", "Orin",
    "Lina", "Kael", "Rhea", "Dax", "Zora", "Finn", "Iris", "Jude",
    "Cleo", "Soren", "Maya", "Theo", "Alba", "Nico", "Etta", "Bram",
]
NAMES_HELD = [
    "Ayla", "Corin", "Faye", "Gale", "Hana", "Ivor", "Juna", "Kira",
    "Lyle", "Mina", "Noel", "Opal", "Perrin", "Quin", "Rory", "Sable",
]
ITEMS = ["book", "letter", "key", "map", "ring", "lamp", "note", "coin"]


def assert_public_path(p: Path) -> None:
    low = str(p).lower()
    for bad in FORBIDDEN_SUBSTRINGS:
        if bad in low:
            raise ValueError(f"PRIVACY GUARD: refusing forbidden path {p} (matched {bad!r})")


def iter_store_docs(store: Path, dom: str, held: bool = False):
    prefix = "HELD" if held else "DOCS"
    bin_path = store / f"{prefix}_{dom}.bin"
    tsv_path = store / f"{prefix}_{dom}.tsv"
    assert_public_path(bin_path)
    assert_public_path(tsv_path)
    with tsv_path.open("r", encoding="utf-8") as tf, bin_path.open("rb") as bf:
        reader = csv.DictReader(tf, delimiter="\t")
        offset = 0
        for row in reader:
            t_len = int(row["title_octets"])
            b_len = int(row["text_octets"])
            bf.seek(offset + t_len)
            body = bf.read(b_len)
            offset += t_len + b_len
            if len(body) == b_len and b_len >= 200:
                cleaned = clean(body, dom)
                if len(cleaned) >= 160:
                    yield cleaned


def trim_utf8(data: bytes) -> bytes:
    """Trim any trailing incomplete UTF-8 sequence (lead or continuation bytes)."""
    n = len(data)
    if not n:
        return data
    # Walk back at most 4 bytes to find the start of the last codepoint.
    i = n - 1
    while i >= max(0, n - 4) and (data[i] & 0xC0) == 0x80:
        i -= 1
    if i < 0 or (data[i] & 0xC0) == 0x80:
        return data[: max(0, n - 4)]
    lead = data[i]
    if lead < 0x80:
        need = 1
    elif (lead & 0xE0) == 0xC0:
        need = 2
    elif (lead & 0xF0) == 0xE0:
        need = 3
    elif (lead & 0xF8) == 0xF0:
        need = 4
    else:
        return data[:i]
    return data if n - i >= need else data[:i]


def iter_synth_train():
    """Deterministic public synthetic arithmetic + causal relation clauses (disjoint from held names)."""
    sum_k = 0
    prod_k = 0
    rel_k = 0
    idx = 0
    while True:
        buf = bytearray()
        for _ in range(40):
            if idx % 3 == 0:
                a = (sum_k * 37 + 13) % 90 + 10
                b = (sum_k * 53 + 7 + (sum_k // 90) * 11) % 90 + 10
                buf.extend(f"{a} + {b} = {a + b}\n".encode())
                sum_k += 1
            elif idx % 3 == 1:
                x = (prod_k * 5 + 3) % 12 + 2
                y = (prod_k * 7 + (prod_k // 12) * 3 + 1) % 12 + 2
                buf.extend(f"{x} * {y} = {x * y}\n".encode())
                prod_k += 1
            else:
                n1 = NAMES_TRAIN[(rel_k * 5) % len(NAMES_TRAIN)]
                n2 = NAMES_TRAIN[(rel_k * 5 + 7) % len(NAMES_TRAIN)]
                n3 = NAMES_TRAIN[(rel_k * 5 + 11) % len(NAMES_TRAIN)]
                n4 = NAMES_TRAIN[(rel_k * 5 + 17) % len(NAMES_TRAIN)]
                it1 = ITEMS[rel_k % len(ITEMS)]
                it2 = ITEMS[(rel_k + 3) % len(ITEMS)]
                if rel_k % 2 == 0:
                    buf.extend(f"{n1} gave the {it1} to {n2}. {n2} thanked {n1}.\n".encode())
                else:
                    buf.extend(
                        f"{n1} gave the {it1} to {n2}. {n3} sold the {it2} to {n4}. "
                        f"{n2} thanked {n1}. {n4} paid {n3}.\n".encode()
                    )
                rel_k += 1
            idx += 1
        buf.extend(b"\n")
        yield bytes(buf)


def build_panel(store: Path, data: Path, out_panel: Path) -> int:
    rows: list[bytes] = []

    # 1. Held-out external public multi-domain rows (16 per domain, 400B continuation)
    for dom, label in (("books", "books"), ("science", "science"), ("code", "code"), ("web", "world"), ("wikidata", "wiki")):
        got = 0
        for doc in iter_store_docs(store, dom, held=True):
            # Pick a clean interior boundary around byte 96..220
            if len(doc) < 620:
                continue
            cut = doc.find(b" ", 100, 220)
            if cut < 0:
                cut = doc.find(b"\n", 80, 220)
            if cut < 0:
                continue
            prompt = doc[: cut + 1]
            ref = doc[cut + 1 : cut + 1 + 384]
            if len(prompt) < 40 or len(ref) < 256:
                continue
            rows.append(f"{label}:{got}".encode() + b"\t" + escape(prompt) + b"\t" + escape(ref) + b"\n")
            got += 1
            if got >= 16:
                break

    # 2. Held-out public GSM8K math questions (16 rows)
    gsm = data / "gsm8k-test/test.jsonl"
    assert_public_path(gsm)
    if gsm.exists():
        got = 0
        for line in gsm.read_text(encoding="utf-8").splitlines():
            rec = json.loads(line)
            q = rec["question"].strip().encode("utf-8")
            cut = q.find(b" ", 48, 120)
            if cut < 0 or len(q) - cut - 1 < 40:
                continue
            rows.append(f"math:{got}".encode() + b"\t" + escape(q[: cut + 1]) + b"\t" + escape(q[cut + 1 :]) + b"\n")
            got += 1
            if got >= 16:
                break

    # 3. Open short prose prompts (testing short-prompt splice resistance, 8 rows)
    prose_prompts = [
        b"The first thing I noticed when I ",
        b"In the quiet hours before dawn, the ",
        b"She placed the heavy wooden box on ",
        b"Most historians agree that the early ",
        b"Walking along the narrow coastal road, we ",
        b"It was difficult to tell whether the ",
        b"After three winters without a steady harvest, ",
        b"Every evening the old clockmaker checked the ",
    ]
    for i, pr in enumerate(prose_prompts):
        rows.append(f"prose:{i}".encode() + b"\t" + escape(pr) + b"\t" + b"." * 512 + b"\n")

    # 4. Held-out synthetic causal clauses (disjoint unseen NAMES_HELD, 16 direct + 16 intervening)
    for i in range(16):
        a = NAMES_HELD[i % len(NAMES_HELD)]
        b = NAMES_HELD[(i + 5) % len(NAMES_HELD)]
        c = NAMES_HELD[(i + 9) % len(NAMES_HELD)]
        d = NAMES_HELD[(i + 13) % len(NAMES_HELD)]
        it1 = ITEMS[i % len(ITEMS)]
        it2 = ITEMS[(i + 4) % len(ITEMS)]
        rows.append(
            f"direct:{i}".encode()
            + b"\t"
            + escape(f"{a} gave the {it1} to {b}. {b} thanked ".encode())
            + b"\t"
            + escape(f"{a}.".encode())
            + b"\n"
        )
        rows.append(
            f"intervening:{i}".encode()
            + b"\t"
            + escape(f"{a} gave the {it1} to {b}. {c} sold the {it2} to {d}. {b} thanked ".encode())
            + b"\t"
            + escape(f"{a}.".encode())
            + b"\n"
        )

    # 5. Held-out synthetic arithmetic (8 sum2 + 8 product)
    for i in range(8):
        a, b = 17 + i * 9, 24 + i * 7
        rows.append(f"sum2:{i}".encode() + b"\t" + escape(f"{a} + {b} = ".encode()) + b"\t" + escape(f"{a + b}".encode()) + b"\n")
        x, y = 4 + (i % 7), 5 + ((i * 3) % 7)
        rows.append(f"product:{i}".encode() + b"\t" + escape(f"{x} * {y} = ".encode()) + b"\t" + escape(f"{x * y}".encode()) + b"\n")

    out_panel.write_bytes(b"".join(rows))
    return len(rows)


def main() -> None:
    ap = argparse.ArgumentParser(description="Pack strictly-public multi-domain Colab corpus & panel")
    ap.add_argument("out_dir", help="Output directory for public_train.bin and public_panel.tsv")
    ap.add_argument("--mb", type=int, default=64, help="Training stream size in MiB (default 64)")
    ap.add_argument(
        "--store",
        default="/home/b/Workspaces/holonics/.local/corpus/store-2026-12-05-worlds",
        help="Common Corpus store directory",
    )
    ap.add_argument(
        "--data",
        default="/home/b/Workspaces/holonics/.local/data",
        help="Public data directory (gsm8k-test)",
    )
    args = ap.parse_args()

    out = Path(args.out_dir)
    out.mkdir(parents=True, exist_ok=True)
    store = Path(args.store)
    data = Path(args.data)

    # Build panel first so we can verify zero overlap if needed
    n_rows = build_panel(store, data, out / "public_panel.tsv")

    target_bytes = args.mb * 1024 * 1024
    # Align cleanly to 16,384-byte moments
    target_bytes = (target_bytes // 16384) * 16384

    iters = {
        dom: (iter_synth_train() if dom == "synth" else iter_store_docs(store, dom, held=False))
        for dom, _ in PUBLIC_DOMAINS
    }
    chunk_target = 8192
    written = 0
    dom_bytes = {dom: 0 for dom, _ in PUBLIC_DOMAINS}
    schedule = [dom for dom, w in PUBLIC_DOMAINS for _ in range(w)]
    pos = 0

    train_path = out / "public_train.bin"
    with train_path.open("wb") as f:
        while written < target_bytes:
            dom = schedule[pos % len(schedule)]
            pos += 1
            buf = bytearray()
            while len(buf) < chunk_target:
                try:
                    doc = next(iters[dom])
                except StopIteration:
                    iters[dom] = iter_synth_train() if dom == "synth" else iter_store_docs(store, dom, held=False)
                    doc = next(iters[dom])
                take = trim_utf8(doc[: chunk_target - len(buf)])
                buf.extend(take)
                buf.extend(b"\n\n")
            rem = target_bytes - written
            if len(buf) > rem:
                trimmed = trim_utf8(bytes(buf[:rem]))
                out_chunk = trimmed + b"\n" * (rem - len(trimmed))
            else:
                out_chunk = bytes(buf)
            f.write(out_chunk)
            written += len(out_chunk)
            dom_bytes[dom] += len(out_chunk)

    meta = {
        "privacy": "strictly_public_external_only",
        "forbidden_excluded": list(FORBIDDEN_SUBSTRINGS),
        "train_bytes": written,
        "moments_16384": written // 16384,
        "domain_bytes": dom_bytes,
        "panel_rows": n_rows,
    }
    (out / "manifest.json").write_text(json.dumps(meta, indent=2) + "\n")
    print(json.dumps(meta, indent=2))


if __name__ == "__main__":
    main()
