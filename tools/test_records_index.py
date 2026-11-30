#!/usr/bin/env -S python3 -I
"""Controls for records_index.py: a file name's words read as a title, a directory of known entries indexed by month with its receipts
directories counted, an index on disk told current or behind, a month's lines taken in a merge's order, two branches that each added a
record merged without a conflict on a stand-in repository (`merge=union`), and the committed research/records/INDEX.md read against
the tree."""
import io
import os
import subprocess
import sys
import tempfile
from contextlib import redirect_stdout

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import records_index  # noqa: E402

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FILES = (
    "README.md",
    "notes.txt",
    "2026-07-10_ALIGN-R0.md",
    "2026-10-05_THE_HNN_READS_A_PASSAGE.md",
    "2026-10-05_ATHENAS_HELD_SUMS_ON_GSM8K.md",
    "2026-10-24_E_IS_A_CHART_AND_THE_RHS_IS_A_FACE.md",
    "2026-11-02_A_VALUE_IS_READ_AT_A_PLACE.md",
    "2026-10-24_A_RECEIPT.json",
    "2026-10-24_A_RECORD_receipts/log.txt",
    "2026-09-07_conditional_phase/read.tsv",
    "receipts/2026-11-14_engine-lift/README.md",
    "receipts/2026-10-05-bank-boundary/out/a.txt",
    "receipts/pair-output-learning-20261006/a.txt",
    "receipts/no-date-here/a.txt",
    "receipts/2026-10-05-lane.txt",
    "stray/x.txt",
)
EMPTY = ("2026-11-03_NOTHING_receipts", "receipts/2026-11-04_nothing")


def quiet(call, *args):
    buf = io.StringIO()
    with redirect_stdout(buf):
        got = call(*args)
    return got, buf.getvalue()


def main():
    passed = 0
    for words, want in (
        ("THE_LINE_FLAILS", "The line flails"),
        ("ALIGN-R0", "Align-R0"),
        ("ATHENAS_HELD_SUMS_AND_THE_HNN_ON_GSM8K", "Athenas held sums and the HNN on GSM8K"),
        ("E_IS_A_CHART_AND_THE_RHS_IS_A_FACE", "E is a chart and the rhs is a face"),
        ("A_VALUE_IS_READ_BY_A_RECEIVER", "A value is read by a receiver"),
        ("THE_DE_BRUIJN_NEWMAN_BOUND_AND_RH", "The de Bruijn Newman bound and RH"),
        ("YANG_MILLS__AND_THE_GPUS", "Yang Mills and the GPUs"),
    ):
        assert records_index.title(words) == want, (words, records_index.title(words))
    passed += 1
    assert records_index.month_of("2026-10-05-bank") == (2026, 10) and records_index.month_of("pair-20261006") == (2026, 10)
    assert records_index.month_of("no-date-here") is None and records_index.month_of("2026-10-05x") is None
    passed += 1

    with tempfile.TemporaryDirectory() as tmp:
        base = os.path.join(tmp, records_index.RECORDS)
        for rel in FILES:
            os.makedirs(os.path.dirname(os.path.join(base, rel)), exist_ok=True)
            open(os.path.join(base, rel), "w", encoding="utf-8").write("x\n")
        for rel in EMPTY:
            os.makedirs(os.path.join(base, rel))

        records, beside, under, alone, unread = records_index.survey(tmp)
        assert [name for _, name in records] == sorted(f for f in FILES if f[:2] == "20" and f.endswith(".md") and "/" not in f), records
        assert beside == {(2026, 10): 1, (2026, 9): 1} and under == {(2026, 11): 1, (2026, 10): 2, None: 1}, (beside, under)
        assert alone == ["2026-10-24_A_RECEIPT.json", "receipts/2026-10-05-lane.txt"] and unread == ["notes.txt", "stray/"], (alone, unread)
        passed += 1

        text, counts, _ = records_index.index(tmp)
        assert counts == {"records": 5, "months": 3, "receipts_dirs": 6, "alone": 2, "unread": 2}, counts
        lines = text.split("\n")
        assert lines[0] == "# Records by date" and text.endswith(")\n"), lines[0]
        # the file holds no count: a count is a line every added record changes, which no merge of two branches joins
        assert "Months: [November 2026](#november-2026), [October 2026](#october-2026), [July 2026](#july-2026)." in lines, text
        head = lines[:lines.index("## November 2026")]
        passed += 1
        body = lines[lines.index("## November 2026"):]
        assert body == [
            "## November 2026",
            "",
            "- 2026-11-02 [A value is read at a place](2026-11-02_A_VALUE_IS_READ_AT_A_PLACE.md)",
            "",
            "## October 2026",
            "",
            "- 2026-10-24 [E is a chart and the rhs is a face](2026-10-24_E_IS_A_CHART_AND_THE_RHS_IS_A_FACE.md)",
            "- 2026-10-05 [Athenas held sums on GSM8K](2026-10-05_ATHENAS_HELD_SUMS_ON_GSM8K.md)",
            "- 2026-10-05 [The HNN reads a passage](2026-10-05_THE_HNN_READS_A_PASSAGE.md)",
            "",
            "## July 2026",
            "",
            "- 2026-07-10 [Align-R0](2026-07-10_ALIGN-R0.md)",
            "",
        ], body
        passed += 1

        current, out = quiet(records_index.check, tmp)
        assert not current and "STALE research/records/INDEX.md:1 holds ``" in out, out
        _, out = quiet(records_index.write, tmp)
        assert "RECORDS_INDEX records=5 months=3 receipts_dirs=6 alone=2 unread=2" in out and "UNREAD research/records/stray/" in out, out
        current, out = quiet(records_index.check, tmp)
        assert current and "STALE" not in out, out
        assert open(os.path.join(base, records_index.INDEX), encoding="utf-8").read() == text
        passed += 1
        # a month's lines in another order are the file names' still (what a merge that joins two sides' lines leaves); a line
        # moved to another month, a line twice and a line missing are not
        path = os.path.join(base, records_index.INDEX)
        a, b = lines.index("- 2026-10-24 [E is a chart and the rhs is a face](2026-10-24_E_IS_A_CHART_AND_THE_RHS_IS_A_FACE.md)"), lines.index("- 2026-10-05 [The HNN reads a passage](2026-10-05_THE_HNN_READS_A_PASSAGE.md)")
        turned = list(lines)
        turned[a], turned[b] = turned[b], turned[a]
        open(path, "w", encoding="utf-8").write("\n".join(turned))
        current, out = quiet(records_index.check, tmp)
        assert current and "ORDER research/records/INDEX.md" in out and "STALE" not in out, out
        july = lines.index("- 2026-07-10 [Align-R0](2026-07-10_ALIGN-R0.md)")
        for other in (lines[:a] + lines[a + 1:july] + [lines[a]] + lines[july:], lines[:a] + [lines[a]] + lines[a:], lines[:a] + lines[a + 1:]):
            open(path, "w", encoding="utf-8").write("\n".join(other))
            current, out = quiet(records_index.check, tmp)
            assert not current and "STALE" in out, (other, out)
        open(path, "w", encoding="utf-8").write(text)
        passed += 1
        open(os.path.join(base, "2026-11-18_A_NEW_RECORD.md"), "w", encoding="utf-8").write("x\n")
        current, out = quiet(records_index.check, tmp)
        assert not current and "holds `- 2026-11-02 [A value" in out and "the file names give `- 2026-11-18 [A new record]" in out, out
        # a record and a receipts directory added to months the index holds leave every line above the months as it was
        os.makedirs(os.path.join(base, "receipts", "2026-11-18_new"))
        open(os.path.join(base, "receipts", "2026-11-18_new", "a.txt"), "w", encoding="utf-8").write("x\n")
        grown, counts, _ = records_index.index(tmp)
        assert counts["records"] == 6 and counts["receipts_dirs"] == 7 and grown.split("\n")[:len(head)] == head, (counts, grown)
        passed += 1

    # Two branches that each added a record of one day, and one a receipts directory, merge without a conflict where the index's
    # lines join (`merge=union`, as the repository's .gitattributes sets it), and the merged index reads current.
    with tempfile.TemporaryDirectory() as tmp:
        base = os.path.join(tmp, records_index.RECORDS)
        os.makedirs(base)

        def git(*words):
            run = subprocess.run(("git", "-c", "user.name=control", "-c", "user.email=control@example.invalid", "-c", "commit.gpgsign=false", "-c", "init.defaultBranch=trunk") + words,
                                 cwd=tmp, capture_output=True, text=True)
            assert run.returncode == 0, (words, run.stdout, run.stderr)
            return run.stdout

        def record(name):
            open(os.path.join(base, name), "w", encoding="utf-8").write("x\n")
            quiet(records_index.write, tmp)
            git("add", "-A")
            git("commit", "-q", "-m", name)

        git("init", "-q")
        attributes = [line for line in open(os.path.join(REPO, ".gitattributes"), encoding="utf-8") if line.startswith(records_index.RECORDS + "/" + records_index.INDEX)]
        assert len(attributes) == 1 and "merge=union" in attributes[0].split(), attributes
        open(os.path.join(tmp, ".gitattributes"), "w", encoding="utf-8").write(attributes[0])
        record("2026-11-29_AN_EARLIER_RECORD.md")
        git("checkout", "-q", "-b", "one")
        record("2026-11-30_A_FIRST_THREADS_RECORD.md")
        os.makedirs(os.path.join(base, "receipts", "2026-11-30_first"))
        record("receipts/2026-11-30_first/README.md")
        git("checkout", "-q", "trunk")
        git("checkout", "-q", "-b", "two")
        record("2026-11-30_A_SECOND_THREADS_RECORD.md")
        record("2026-11-30_THE_SECOND_THREADS_OTHER_RECORD.md")
        git("merge", "-q", "--no-edit", "one")
        merged = open(os.path.join(base, records_index.INDEX), encoding="utf-8").read()
        assert "<<<<<<<" not in merged and merged.count("- 2026-11-30 ") == 3, merged
        current, out = quiet(records_index.check, tmp)
        assert current and "STALE" not in out, out
        passed += 1

    current, out = quiet(records_index.check, REPO)
    assert current, "research/records/INDEX.md is behind the file names: run `python3 tools/records_index.py write`\n" + out
    passed += 1
    print(f"records_index controls: {passed} passed")


if __name__ == "__main__":
    main()
