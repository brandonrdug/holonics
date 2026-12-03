#!/usr/bin/env -S python3 -I
"""Controls of engine_guide_check.py (host text only; no crate is built and the tree's own guide is not read).

The check's null is held to planted omissions: on a small tree whose guide has a row for every dispatched word and every module,
it prints the count line alone and exits 0; the same tree with one word's row taken out prints that word and no other, with one
module's row taken out that module and no other, and exits 1. The forms that could pass an omission are planted too: a word that
stands only in the section's prose or in another section's table, a word that is the head of a longer word (`set-rate` beside
`set-rate-window`), a module that shares its name with one in another directory (`units.rs` beside `field/units.rs`), a row for a
word the binary no longer dispatches, a module declared with no file, and a guide that lost a section's heading.

  test_engine_guide_check.py     print FAIL lines and the count line; exit 1 on any
"""
import io
import os
import subprocess
import sys
import tempfile
from contextlib import redirect_stdout

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import engine_guide_check  # noqa: E402

MAIN = '''fn main() {
    if rest.first().map(String::as_str) != Some("pick-language") {
        return usage();
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-far") {
        return read_far(args);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("set-rate-window") {
        return set_rate_window(args);
    }
    match rest.get(1).map(String::as_str) {
        Some("train-store") => train(args),
        Some("set-rate") => set_rate(args),
        Some("read-far") => read_far(args),
        _ => usage(),
    }
}
'''

LIB = '''//! The engine.
pub mod codec;
pub mod field;
pub mod number;
pub(crate) mod units;
mod width;
'''

FILES = ["codec.rs", "field.rs", "number/mod.rs", "number/word.rs", "units.rs", "width.rs", "field/scale.rs", "field/units.rs",
         "field/moment/tests.rs"]

WORD_ROWS = {
    "train-store": "| `train-store` | `train` | trains sections | `STORE_SECTION` |",
    "set-rate": "| `set-rate`, `set-rate-window` | `host` | the rate set; its window set | `SET_RATE` |",
    "read-far": "| `read-far` | `host` | what a place takes from the far field | `FAR` |",
}

MODULE_ROWS = {
    "codec.rs": "| [`codec.rs`](../crates/engine/src/codec.rs) | 10 | the boundary chart |",
    "field.rs": "| [`field.rs`](../crates/engine/src/field.rs) | 10 | the field |",
    "number/mod.rs": "| [`number/`](../crates/engine/src/number/mod.rs) | 10 | the number |",
    "units.rs": "| [`units.rs`](../crates/engine/src/units.rs) | 10 | the codec's units |",
    "width.rs": "| [`width.rs`](../crates/engine/src/width.rs) | 10 | the grains |",
    "field/scale.rs": "| [`field/scale.rs`](../crates/engine/src/field/scale.rs) | 10 | the level above |",
    "field/units.rs": "| [`field/units.rs`](../crates/engine/src/field/units.rs) | 10 | the level's units |",
    "field/moment/tests.rs": "| `crates/engine/src/field/moment/tests.rs` | 10 | the moment's tests |",
}


def guide(words=WORD_ROWS, modules=MODULE_ROWS, commands="## 7. The commands", table="## 12. The modules", prose=""):
    """A guide with one row a word and one a module; `prose` stands in the commands' section outside its table."""
    return "\n".join([
        "# The engine", "",
        "## 3. The pipeline", "",
        "| Phase | Host module |", "|---|---|",
        "| cut | `set-rate` is named here, in another section's table, and so is crates/engine/src/field/units.rs |", "",
        commands, "", f"`athena MODE pick-language WORD`. {prose}", "",
        "| Word | Mode | What it does | Its lines |", "|---|---|---|---|", *words.values(), "",
        "## 8. A reading route", "", "1. `read-far` again, in a list.", "",
        table, "",
        "| Path | Lines | What it holds |", "|---|---|---|", *modules.values(), "",
    ]) + "\n"


def without(rows, key):
    return {k: v for k, v in rows.items() if k != key}


def plant(root, text, lib=LIB, files=FILES):
    """The small tree at `root` with `text` as its guide."""
    for path, body in [("docs/THE_ENGINE.md", text), ("crates/athena/src/main.rs", MAIN), ("crates/engine/src/lib.rs", lib),
                       *[(f"crates/engine/src/{name}", "//! A module.\n") for name in files]]:
        full = os.path.join(root, path)
        os.makedirs(os.path.dirname(full), exist_ok=True)
        with open(full, "w", encoding="utf-8") as handle:
            handle.write(body)


def lines_of(text, lib=LIB, files=FILES):
    """What the check prints on the small tree with `text` as its guide, its exit status as a process, and that process's output."""
    with tempfile.TemporaryDirectory() as root:
        plant(root, text, lib, files)
        buf = io.StringIO()
        with redirect_stdout(buf):
            engine_guide_check.read(root)
        tool = os.path.join(os.path.dirname(os.path.abspath(__file__)), "engine_guide_check.py")
        ran = subprocess.run([sys.executable, "-I", tool, root], capture_output=True, text=True)
    return buf.getvalue().splitlines(), ran.returncode, ran.stdout.splitlines()


def main():
    failures = []

    def check(name, got, want):
        if got != want:
            failures.append(f"{name}: got {got!r}, want {want!r}")

    def defects(name, text, want, count, **tree):
        """The check on `text` prints the defect lines that open with `want` (in order), then `count`, and exits 1 where any stands."""
        printed, status, as_process = lines_of(text, **tree)
        check(f"{name}: the lines", [" ".join(line.split(" ")[:2]) for line in printed[:-1]], want)
        check(f"{name}: the count line", printed[-1], count)
        check(f"{name}: the exit", status, 1 if want else 0)
        check(f"{name}: as a process", as_process, printed)

    check("the dispatched words", engine_guide_check.dispatched(MAIN),
          {"read-far": 5, "set-rate-window": 8, "train-store": 12, "set-rate": 13})
    check("a section's first cells", engine_guide_check.first_cells([(1, "| a | b |"), (2, "|---|:-:|"), (3, "text"), (4, "| `c`, `d` | e |")]),
          [(1, " a "), (4, " `c`, `d` ")])

    whole = "ENGINE_GUIDE words=4 listed=4 modules=8 tabled=8 defects=0"
    defects("a whole guide", guide(), [], whole)
    # One word's row taken out: that word and no other. Its name in another section's table and in a list does not stand for a row.
    defects("a word's row taken out", guide(words=without(WORD_ROWS, "read-far")), ["UNLISTED_WORD read-far"],
            "ENGINE_GUIDE words=4 listed=3 modules=8 tabled=8 defects=1")
    # A word named in the section's prose and in no row is unlisted.
    defects("a word in the prose alone", guide(words=without(WORD_ROWS, "train-store"), prose="The trainer is `train-store`."),
            ["UNLISTED_WORD train-store"], "ENGINE_GUIDE words=4 listed=3 modules=8 tabled=8 defects=1")
    # A longer word's row does not stand for the word it begins with, nor the shorter for the longer.
    longer = dict(WORD_ROWS, **{"set-rate": "| `set-rate-window` | `host` | the rate's window set | `SET_RATE` |"})
    defects("the head of a longer word", guide(words=longer), ["UNLISTED_WORD set-rate"],
            "ENGINE_GUIDE words=4 listed=3 modules=8 tabled=8 defects=1")
    shorter = dict(WORD_ROWS, **{"set-rate": "| `set-rate` | `host` | the rate set | `SET_RATE` |"})
    defects("a longer word", guide(words=shorter), ["UNLISTED_WORD set-rate-window"],
            "ENGINE_GUIDE words=4 listed=3 modules=8 tabled=8 defects=1")
    # A row for a word the binary does not dispatch, and the selector, which is no command word.
    retired = dict(WORD_ROWS, **{"gone": "| `read-gone`, `pick-language` | `host` | a retired reading | `GONE` |"})
    defects("a row for no dispatched word", guide(words=retired), ["UNDISPATCHED_WORD pick-language", "UNDISPATCHED_WORD read-gone"],
            "ENGINE_GUIDE words=4 listed=4 modules=8 tabled=8 defects=2")

    # One module's row taken out: that module and no other. The codec's `units.rs` does not stand for the level's, nor the level's
    # for the codec's, and a path named in another section's table does not stand for a row.
    for gone in ["field/units.rs", "units.rs", "number/mod.rs", "field/moment/tests.rs", "width.rs"]:
        defects(f"the row of {gone} taken out", guide(modules=without(MODULE_ROWS, gone)), [f"UNTABLED_MODULE crates/engine/src/{gone}"],
                "ENGINE_GUIDE words=4 listed=4 modules=8 tabled=7 defects=1")
    # A file of a directory module that lib.rs does not declare is not asked for (`number/word.rs`); a declared module with no file
    # is named as its `x.rs` and said to have none.
    printed, _, _ = lines_of(guide(), lib=LIB + "pub mod ratio;\n")
    check("a declared module with no file", printed[:-1],
          ["UNTABLED_MODULE crates/engine/src/ratio.rs (docs/THE_ENGINE.md's table of modules has no row for it; lib.rs declares it "
           "and no file holds it)"])
    # A new file under field/ is asked for the day it stands.
    defects("a new file under field/", guide(), ["UNTABLED_MODULE crates/engine/src/field/fovea.rs"],
            "ENGINE_GUIDE words=4 listed=4 modules=9 tabled=8 defects=1", files=FILES + ["field/fovea.rs"])

    # Both planted at once, and a guide that lost a heading: the section is named once, and what it held is named too.
    defects("a word and a module", guide(words=without(WORD_ROWS, "read-far"), modules=without(MODULE_ROWS, "field/scale.rs")),
            ["UNLISTED_WORD read-far", "UNTABLED_MODULE crates/engine/src/field/scale.rs"],
            "ENGINE_GUIDE words=4 listed=3 modules=8 tabled=7 defects=2")
    defects("no modules' heading", guide(table="## 12. Files"), ["NO_SECTION docs/THE_ENGINE.md"] + ["UNTABLED_MODULE crates/engine/src/" + m for m in
            ["codec.rs", "field.rs", "number/mod.rs", "units.rs", "width.rs", "field/scale.rs", "field/units.rs", "field/moment/tests.rs"]],
            "ENGINE_GUIDE words=4 listed=4 modules=8 tabled=0 defects=9")
    defects("no commands' heading", guide(commands="## The commands"), ["NO_SECTION docs/THE_ENGINE.md"] + ["UNLISTED_WORD " + w for w in
            ["read-far", "set-rate", "set-rate-window", "train-store"]], "ENGINE_GUIDE words=4 listed=0 modules=8 tabled=8 defects=5")

    for line in failures:
        print(f"FAIL {line}")
    print(f"ENGINE_GUIDE_CONTROLS failures={len(failures)}")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
