#!/usr/bin/env -S python3 -I
"""size_check.py: the tree's sizes against their ceilings (SIZES.tsv at the root). A host instrument: no law, no state.

Reason (December 6): forty-one reviews asked for consolidation and each added text; nothing in the tree had to get smaller, and the
engine's crates doubled in the nineteen days after a plan to consolidate them. A size that only a sentence guards grows.

  size_check.py                    Every measure beside its ceiling. Prints one `OVER` line a measure above its ceiling and exits 1 on
                                   any. A measure under its ceiling prints the ceiling it can fall to.
  size_check.py write              Lowers every ceiling to today's size. A measure above its ceiling is left alone and reported.
  size_check.py write --raise M..  The same, and the named measures' ceilings rise to today's size. The diff of SIZES.tsv then shows
                                   the rise, and the change that makes it says why.

  size_check.py --check-unary-dials [--max N] [PATH...]
                                   Detects unary `1 + 1 + 1` literal smuggling (3+ summed `1`s) in C/H files.
                                   Prints per-file breakdown and total; exits 1 if total > N (default 0).

Sizes are read from the paths git tracks, in the working tree. ROOT is the directory above this file.
"""
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TABLE = os.path.join(ROOT, "SIZES.tsv")
RULEBOOK = ("CLAUDE.md", "README.md", "AGENTS.md", "CONSTRUCTION_STATE.md")
LIBRARY = ("src/", "programs/", "reference/", "Makefile")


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


def code(p):  # a C file as the compiler reads it: comments gone, strings and characters blanked
    text = subprocess.run(["cc", "-fpreprocessed", "-dD", "-E", "-P", "-x", "c", os.path.join(ROOT, p)], capture_output=True,
                          text=True).stdout
    return re.sub(r"'([^'\\]|\\.)*'", "0", re.sub(r'"([^"\\]|\\.)*"', '""', text))


LITERAL = re.compile(r"(?<![A-Za-z0-9_.])(0[xX][0-9a-fA-F]+|[0-9]+)[uUlLwWbB]*(?![A-Za-z0-9_.])")
WORDS = re.compile(r"\b(u8|u16|u32|u64|u128|u?int(8|16|32|64)_t|uintptr_t)\b")
SIGNED = re.compile(r"\b(int|long|short|signed|ssize_t|ptrdiff_t|intptr_t|intmax_t)\b")


def census(paths):  # written sizes, fixed word widths, signed types: each only falls (December 8)
    lits = words = signs = 0
    for p in paths:
        c = code(p)
        lits += sum(1 for m in LITERAL.finditer(c) if m.group(1).lower().lstrip("0x") not in ("", "1"))
        words += len(WORDS.findall(c))
        signs += len(SIGNED.findall(re.sub(r"\bunsigned( (long long|long|int|short|char))?", "", c)))
    return lits, words, signs


def measures():
    t = tracked()
    under = lambda *prefixes: [p for p in t if p.startswith(prefixes)]
    lits, words, signs = census([p for p in under("src/") if p.endswith((".c", ".h"))])
    return {
        "library_literals": lits,
        "library_fixed_words": words,
        "library_signed_types": signs,
        "rulebook_octets": octets([p for p in t if p in RULEBOOK]),
        "library_lines": lines(under(*LIBRARY)),
        "tools_files": len(under("tools/")),
        "tools_lines": lines(under("tools/")),
        "guides_octets": octets([p for p in under("docs/") if not p.startswith("docs/atlas/")]),
        "atlas_rows": lines([p for p in under("docs/atlas/") if p.endswith(".tsv")]),
        "records_files": len(under("research/records/")),
        "research_octets": octets(under("research/")),
        "lean_lines": lines([p for p in under("lean/") if p.endswith(".lean")]),
    }


def read_table():
    rows = []
    with open(TABLE, encoding="utf-8") as f:
        for line in f:
            if line.strip() and not line.startswith("#"):
                name, ceiling, what = line.rstrip("\n").split("\t")
                rows.append((name, int(ceiling), what))
    return rows


ONE_TERM = r"(?:\(\s*(?:size_t|span|word|unsigned(?:\s+long(?:\s+long)?)?)\s*\)\s*)?1[uUlLwWbB]*"
UNARY_DIAL = re.compile(rf"(?<![A-Za-z0-9_.]){ONE_TERM}(?:\s*\+\s*{ONE_TERM}){{2,}}(?![A-Za-z0-9_.])")


def strip_keep_lines(text):  # blank comments, strings, and char literals while preserving newlines
    pat = re.compile(r"//[^\n]*|/\*[\s\S]*?\*/|\"([^\"\\]|\\.)*\"|'([^'\\]|\\.)*'")
    return pat.sub(lambda m: "\n" * m.group(0).count("\n") if m.group(0).startswith("/*") else ("0" if m.group(0).startswith("'") else '""'), text)


def check_unary_dials(paths, max_allowed=0):
    total = 0
    by_mod = {}
    for p in paths:
        full = p if os.path.isabs(p) else os.path.join(ROOT, p)
        with open(full, encoding="utf-8", errors="replace") as f:
            stripped = strip_keep_lines(f.read())
        hits = []
        for idx, line in enumerate(stripped.splitlines(), 1):
            for m in UNARY_DIAL.finditer(line):
                hits.append((idx, m.group(0).strip()))
        if hits:
            rel = os.path.relpath(full, ROOT).replace("\\", "/")
            mod = "/".join(rel.split("/")[:2])
            by_mod[mod] = by_mod.get(mod, 0) + len(hits)
            total += len(hits)
            print(f"{rel}: {len(hits)} (first: L{hits[0][0]} `{hits[0][1]}`)")
    print(f"UNARY_DIALS total={total} max={max_allowed} by_mod={dict(sorted(by_mod.items()))}")
    return 1 if total > max_allowed else 0


def main(argv):
    if argv[:1] == ["--check-unary-dials"]:
        rest = argv[1:]
        max_allowed = 0
        if len(rest) >= 2 and rest[0] == "--max":
            max_allowed = int(rest[1])
            rest = rest[2:]
        paths = rest or [p for p in tracked() if p.startswith("src/") and p.endswith((".c", ".h"))]
        return check_unary_dials(paths, max_allowed=max_allowed)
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
