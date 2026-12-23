#!/usr/bin/env python3
"""Live Convergence Microscope for Athena (Stage 9.A).

Runs fast (<20s CPU) diagnostic checks on any saved checkpoint or small sample corpus:
  1. Organ ignition & checkpoint status (`athena status`) including CausalFaces
     boundary-prefix certification and competing-risk survival totals.
  2. Unseen entity-binding, actor-reversal incidence, post-period boundary exit
     (catching glued 'Bryn.boo' regressions), and false-join controls via `athena say`.

Usage:
    python3 tools/live_microscope.py STATE_DIR
    python3 tools/live_microscope.py --canary [CORPUS_TXT]
"""
import argparse
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ATHENA = ROOT / "build" / "athena"

SENTINEL_PROMPTS = [
    ("unseen_fwd",  "Vexa gave the book to Zorb. Zorb thanked ", "Vexa"),
    ("unseen_swap", "Zorb gave the book to Vexa. Vexa thanked ", "Zorb"),
    ("two_first_a", "Bryn gave the book to Tera. Ciro gave the book to Sila. Tera thanked ", "Bryn"),
    ("two_first_b", "Ciro gave the book to Tera. Bryn gave the book to Sila. Tera thanked ", "Ciro"),
    ("two_last_a",  "Bryn gave the book to Tera. Ciro gave the book to Sila. Sila thanked ", "Ciro"),
    ("two_last_b",  "Ciro gave the book to Tera. Bryn gave the book to Sila. Sila thanked ", "Bryn"),
    ("code_1arg",   "def total_cost(price):\\n    return ", "price"),
    ("code_2arg",   "def area(width, height):\\n    return ", "width"),
    ("arith_neg",   "26 - 83 = ", "-57"),
    ("arith_pos",   "47 + 85 = ", "132"),
]


def run_status(state_dir: Path) -> str:
    res = subprocess.run([str(ATHENA), "status", str(state_dir), "card=here"],
                         capture_output=True, text=True, check=True)
    return res.stdout


def run_say_batch(state_dir: Path, prompts: list[tuple[str, str, str]], n_bytes: int = 24):
    payload = "\n".join(p for _, p, _ in prompts) + "\n"
    res = subprocess.run([str(ATHENA), "say", str(state_dir), "card=here"],
                         input=payload, capture_output=True, text=True, check=True)
    outs = [line[:n_bytes] for line in res.stdout.splitlines()]
    results = []
    for (tag, _prompt, want), out in zip(prompts, outs):
        exact_word = out.startswith(want)
        rest = out[len(want):] if exact_word else ""
        clean_boundary = exact_word and (
            rest.startswith(".") or rest.startswith("\\n") or rest.startswith(" ")
        )
        glued_after_dot = exact_word and rest.startswith(".") and not (
            rest.startswith(". ") or rest.startswith(".\\n")
        )
        results.append((tag, want, exact_word, clean_boundary, glued_after_dot, out))
    return results


def make_canary_corpus(dst: Path):
    """Deterministic ~200 KiB multi-domain convergence canary (prose + dialogue + code + arith)."""
    lines = []
    names = [
        "Ada", "Ben", "Cora", "Dan", "Eva", "Finn", "Gwen", "Hugo",
        "Iris", "Jack", "Kira", "Leo", "Mina", "Noah", "Olga", "Paul",
        "Quinn", "Rosa", "Sam", "Tara", "Uma", "Vera", "Will", "Yuki",
        "Zoe", "Omar", "Lina", "Owen", "Nora", "Milo", "Ruby", "Otto",
    ]
    verbs = ["gave", "sent", "passed", "showed"]
    reply = ["thanked", "greeted"]
    objs = ["book", "key", "map", "cup", "hat", "pen", "box", "lamp"]
    animals = ["wolf", "fox", "deer", "bear", "crow", "duck", "goat", "hare", "seal", "swan"]
    roles = ["baker", "tailor", "miller", "farmer", "singer", "painter", "pilot", "judge", "nurse", "monk"]
    cities = ["Rome", "Oslo", "Kyiv", "Lima", "Riga", "Bern", "Cork", "York", "Graz", "Bath"]
    for i in range(800):
        a = names[(i * 7) % len(names)]
        b = names[(i * 11 + 3) % len(names)]
        if a == b:
            b = names[(i + 1) % len(names)]
        v = verbs[i % len(verbs)]
        r = reply[(i // 4) % len(reply)]
        obj = objs[i % len(objs)]
        lines.append(f"{a} {v} the {obj} to {b}. {b} {r} {a}.\n")
        an1, an2 = animals[i % len(animals)], animals[(i * 3 + 1) % len(animals)]
        if an1 == an2:
            an2 = animals[(i + 1) % len(animals)]
        lines.append(f"The {an1} chased the {an2}. The {an2} ran from the {an1}.\n")
        r1, r2 = roles[(i * 5) % len(roles)], roles[(i * 7 + 2) % len(roles)]
        if r1 == r2:
            r2 = roles[(i + 1) % len(roles)]
        lines.append(f"The {r1} spoke to the {r2}. The {r2} greeted the {r1}.\n")
        c1, c2 = cities[i % len(cities)], cities[(i * 3 + 2) % len(cities)]
        if c1 == c2:
            c2 = cities[(i + 1) % len(cities)]
        lines.append(f"{c1} is north of {c2}. {c2} is south of {c1}.\n")
        if i % 6 == 0:
            p, q = f"var_{i}", f"val_{i}"
            lines.append(f"def fn_{i}({p}):\n    return {p}\n")
            lines.append(f"def sum_{i}({p}, {q}):\n    return {p} + {q}\n")
        if i % 4 == 0:
            x = (i * 17 + 13) % 97
            y = (i * 29 + 7) % 97
            lines.append(f"{x} + {y} = {x + y}\n{x} - {y} = {x - y}\n")
    dst.write_text("".join(lines), encoding="utf-8")


def inspect_state(state_dir: Path, n_bytes: int):
    print("=== ATHENA LIVE CONVERGENCE MICROSCOPE ===")
    print(f"state: {state_dir}")
    print("--- 1. ORGAN IGNITION & SURVIVAL STATUS ---")
    for line in run_status(state_dir).splitlines():
        if line.startswith(("athena ", "heard:", "level ", "counters:", "causal:", "returns:", "binder:")):
            print(" ", line)
    print("--- 2. SENTINEL PROBES (IDENTITY, INCIDENCE, POST-PERIOD EXIT) ---")
    rows = run_say_batch(state_dir, SENTINEL_PROMPTS, n_bytes)
    n_ok = sum(1 for r in rows if r[2])
    n_clean = sum(1 for r in rows if r[3])
    n_glued = sum(1 for r in rows if r[4])
    for tag, want, ok, clean, glued, out in rows:
        flag = "GLUED" if glued else ("OK" if clean else ("WORD" if ok else "MISS"))
        print(f"  [{flag:5s}] {tag:12s} want={want:6s} | {out}")
    print(f"summary: word={n_ok}/{len(rows)} clean_boundary={n_clean}/{len(rows)} glued_after_dot={n_glued}")


def main():
    ap = argparse.ArgumentParser(description="Live Convergence Microscope for Athena")
    ap.add_argument("state", nargs="?", help="Existing Athena state directory")
    ap.add_argument("--canary", nargs="?", const="", help="Train a fast CPU convergence canary (optional corpus path)")
    ap.add_argument("--bytes", type=int, default=24, help="Continuation bytes per sentinel prompt")
    args = ap.parse_args()
    if not ATHENA.exists():
        sys.exit(f"missing {ATHENA}; run `make build/athena` first")
    if args.canary is not None:
        with tempfile.TemporaryDirectory() as td:
            t = Path(td)
            corpus = Path(args.canary) if args.canary else t / "canary.txt"
            if not args.canary:
                make_canary_corpus(corpus)
            st = t / "state"
            subprocess.run([str(ATHENA), "new", str(st), "card=here"], check=True, stdout=subprocess.DEVNULL)
            subprocess.run([str(ATHENA), "hear", str(st), str(corpus), "card=here"],
                           check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            inspect_state(st, args.bytes)
    elif args.state:
        inspect_state(Path(args.state), args.bytes)
    else:
        ap.error("provide STATE_DIR or --canary")


if __name__ == "__main__":
    main()
