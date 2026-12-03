#!/usr/bin/env -S python3 -I
"""Read the engine's guide (docs/THE_ENGINE.md) against the code it describes, from the text alone.

Two lists of the guide are held to the tree. Its section of the commands (the heading that opens `## 7.`) has one table row a
command word, the word in backticks in the row's first cell, and the binary's dispatch (crates/athena/src/main.rs) compares its
arguments with `Some("word")`: every dispatched word has a row, and every word a row names is dispatched. The selector, which the
binary compares with its first argument, is no command word. Its section of the modules (the heading that ends `The modules`) has
one table row a file, the file's path in the row's first cell: every module that crates/engine/src/lib.rs declares (`x.rs`, or
`x/mod.rs` where the module is a directory) and every `.rs` file under crates/engine/src/field/ has a row. A row for a file that
left the tree is a broken link, which link_check.py reads.

Reason (December 3): the binary dispatched 118 words and the guide's section listed 64 of them, while `main.rs`'s own first lines
said that the section lists every one. The guide named four of the thirteen files under crates/engine/src/field/ and neither of
the two modules called `units` (crates/engine/src/units.rs, the boundary codec's, and crates/engine/src/field/units.rs, the
level's). Nothing printed either.

  engine_guide_check.py [ROOT]     print one line a defect and the count line; exit 1 where any stands

ROOT defaults to the directory above this file.
"""
import os
import re
import sys

GUIDE = "docs/THE_ENGINE.md"
DISPATCH = "crates/athena/src/main.rs"
ENGINE = "crates/engine/src"
WORD = re.compile(r'Some\("([a-z0-9-]+)"\)')
MODULE = re.compile(r"^\s*(?:pub(?:\([a-z]+\))?\s+)?mod\s+([a-z_0-9]+)\s*;", re.M)
SPAN = re.compile(r"`([^`]+)`")
PATH = re.compile(r"crates/[A-Za-z0-9_./-]+\.rs")
COMMANDS = re.compile(r"^## 7\.")
MODULES = re.compile(r"^## .*The modules\s*$")


def dispatched(source):
    """The command words the binary dispatches, each with the first line that compares an argument with it. A word compared with
    the first argument (`rest.first()`) is the selector and is left out."""
    out = {}
    for n, line in enumerate(source.split("\n"), 1):
        if "rest.first()" in line:
            continue
        for word in WORD.findall(line):
            out.setdefault(word, n)
    return out


def section(guide, heading):
    """The guide's lines from the first heading that `heading` matches to the next heading of its depth, as (line number, text);
    empty where no heading matches."""
    out, inside = [], False
    for n, line in enumerate(guide.split("\n"), 1):
        if inside and line.startswith("## "):
            break
        if not inside and heading.match(line):
            inside = True
        if inside:
            out.append((n, line))
    return out


def first_cells(lines):
    """The first cell of every table row among `lines`, as (line number, cell); the header's rule (`|---|`) is left out."""
    out = []
    for n, line in lines:
        if not line.startswith("|"):
            continue
        cell = line[1:].split("|", 1)[0]
        if set(cell.strip()) <= set("-: "):
            continue
        out.append((n, cell))
    return out


def listed_words(guide):
    """The words the commands' section has a row for: every code span of a row's first cell that has a word's shape (lowercase
    letters, digits and hyphens), with its line."""
    out = {}
    for n, cell in first_cells(section(guide, COMMANDS)):
        for span in SPAN.findall(cell):
            if re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", span):
                out.setdefault(span, n)
    return out


def tabled(guide):
    """The paths the modules' section has a row for: every `crates/….rs` in a row's first cell (a link's target counts)."""
    out = set()
    for _, cell in first_cells(section(guide, MODULES)):
        out.update(PATH.findall(cell))
    return out


def modules(root):
    """The engine's modules as paths under ROOT: what lib.rs declares, each as its file, and every `.rs` file under field/. A
    declared module with no file is returned as its `x.rs` path, so the read names it."""
    with open(os.path.join(root, ENGINE, "lib.rs"), encoding="utf-8") as handle:
        declared = MODULE.findall(handle.read())
    out = []
    for name in declared:
        as_dir = f"{ENGINE}/{name}/mod.rs"
        out.append(as_dir if os.path.isfile(os.path.join(root, as_dir)) else f"{ENGINE}/{name}.rs")
    for at, _, files in sorted(os.walk(os.path.join(root, ENGINE, "field"))):
        for name in sorted(files):
            if name.endswith(".rs"):
                out.append(os.path.relpath(os.path.join(at, name), root).replace(os.sep, "/"))
    return out


def read(root):
    """The check of the tree at `root`, printed: the defect lines, then the count line. Returns the defect lines."""
    with open(os.path.join(root, GUIDE), encoding="utf-8") as handle:
        guide = handle.read()
    with open(os.path.join(root, DISPATCH), encoding="utf-8") as handle:
        words = dispatched(handle.read())
    defects = []
    if not section(guide, COMMANDS):
        defects.append(f"NO_SECTION {GUIDE} (no heading opens `## 7.`, the commands' section)")
    if not section(guide, MODULES):
        defects.append(f"NO_SECTION {GUIDE} (no heading ends `The modules`, the modules' table)")
    rows = listed_words(guide)
    for word in sorted(words):
        if word not in rows:
            defects.append(f"UNLISTED_WORD {word} ({DISPATCH}:{words[word]} dispatches it; {GUIDE} §7 has no row for it)")
    for word in sorted(rows):
        if word not in words:
            defects.append(f"UNDISPATCHED_WORD {word} ({GUIDE}:{rows[word]} has a row for it; {DISPATCH} dispatches no such word)")
    held, table = modules(root), tabled(guide)
    for path in held:
        if path not in table:
            gone = "" if os.path.isfile(os.path.join(root, path)) else "; lib.rs declares it and no file holds it"
            defects.append(f"UNTABLED_MODULE {path} ({GUIDE}'s table of modules has no row for it{gone})")
    for line in defects:
        print(line)
    print(f"ENGINE_GUIDE words={len(words)} listed={sum(w in rows for w in words)} modules={len(held)} "
          f"tabled={sum(p in table for p in held)} defects={len(defects)}")
    return defects


def main():
    if len(sys.argv) > 2 or (len(sys.argv) == 2 and sys.argv[1].startswith("-")):
        sys.exit(__doc__)
    root = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    sys.exit(1 if read(root) else 0)


if __name__ == "__main__":
    main()
