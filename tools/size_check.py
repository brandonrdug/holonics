#!/usr/bin/env -S python3 -I
"""size_check.py: the tree's sizes against their ceilings (SIZES.tsv at the root). A host instrument: no law, no state.

Reason (December 6): forty-one reviews asked for consolidation and each added text; nothing in the tree had to get smaller, and the
engine's crates doubled in the nineteen days after a plan to consolidate them. A size that only a sentence guards grows.

  size_check.py                    Every measure beside its ceiling. Prints one `OVER` line a measure above its ceiling and exits 1 on
                                   any. A measure under its ceiling prints the ceiling it can fall to.
  size_check.py write              Lowers every ceiling to today's size. A measure above its ceiling is left alone and reported.
  size_check.py write --raise M..  The same, and the named measures' ceilings rise to today's size. The diff of SIZES.tsv then shows
                                   the rise, and the change that makes it says why.

Sizes are read from the paths git tracks, in the working tree. ROOT is the directory above this file.
"""
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TABLE = os.path.join(ROOT, "SIZES.tsv")
RULEBOOK = ("CLAUDE.md", "README.md", "AGENTS.md", "CONSTRUCTION_STATE.md")
ENGINE = ("crates/engine/", "crates/engine-cuda/", "crates/athena/")
LEVEL = ("crates/hnn/", "crates/hnn-card/")


def tracked():
    out = subprocess.run(["git", "-C", ROOT, "ls-files", "-z"], capture_output=True, check=True).stdout
    return [p for p in out.decode("utf-8", "surrogateescape").split("\0") if p and os.path.isfile(os.path.join(ROOT, p))]


def octets(paths):
    return sum(os.path.getsize(os.path.join(ROOT, p)) for p in paths)


def lines(paths):
    total = 0
    for p in paths:
        with open(os.path.join(ROOT, p), "rb") as f:
            total += f.read().count(b"\n")
    return total


def measures():
    t = tracked()
    under = lambda *prefixes: [p for p in t if p.startswith(prefixes)]
    return {
        "rulebook_octets": octets([p for p in t if p in RULEBOOK]),
        "engine_lines": lines(under(*ENGINE)),
        "level_lines": lines(under(*LEVEL)),
        "tools_files": len(under("tools/")),
        "tools_lines": lines(under("tools/")),
        "guides_octets": octets([p for p in under("docs/") if not p.startswith("docs/atlas/")]),
        "atlas_rows": lines([p for p in under("docs/atlas/") if p.endswith(".tsv")]),
        "records_files": len(under("research/records/")),
        "research_octets": octets(under("research/")),
        "lean_lines": lines([p for p in under("lean/") if p.endswith(".lean")]),
        "law_lines": lines(under("law/")),
    }


def read_table():
    rows = []
    with open(TABLE, encoding="utf-8") as f:
        for line in f:
            if line.strip() and not line.startswith("#"):
                name, ceiling, what = line.rstrip("\n").split("\t")
                rows.append((name, int(ceiling), what))
    return rows


def main(argv):
    now, rows = measures(), read_table()
    unknown = sorted(set(now) ^ {name for name, _, _ in rows})
    if unknown:
        print("SIZE_CHECK the table and the measures differ: " + " ".join(unknown))
        return 1
    if argv[:1] == ["write"]:
        raised = set(argv[2:]) if argv[1:2] == ["--raise"] else set()
        with open(TABLE, encoding="utf-8") as f:
            head = [line for line in f if line.startswith("#")]
        with open(TABLE, "w", encoding="utf-8") as f:
            f.writelines(head)
            for name, ceiling, what in rows:
                f.write(f"{name}\t{now[name] if now[name] < ceiling or name in raised else ceiling}\t{what}\n")
        rows = read_table()
    over = 0
    for name, ceiling, _ in rows:
        if now[name] > ceiling:
            over += 1
            print(f"OVER {name} {now[name]} ceiling {ceiling} (+{now[name] - ceiling})")
        elif now[name] < ceiling:
            print(f"UNDER {name} {now[name]} ceiling {ceiling}: run `python3 tools/size_check.py write` to lower it")
    print(f"SIZE_CHECK measures={len(rows)} over={over}")
    return 1 if over else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
