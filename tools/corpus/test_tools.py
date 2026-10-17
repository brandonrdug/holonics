"""Synthetic boundary-contract tests; never opens the project corpus or real exclusions."""

import hashlib
import importlib.util
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import unittest


TOOL = Path(__file__).with_name("frame_corpus.py")
spec = importlib.util.spec_from_file_location("frame_corpus", TOOL)
frame_corpus = importlib.util.module_from_spec(spec)
spec.loader.exec_module(frame_corpus)


def run(*args, check=True):
    return subprocess.run([sys.executable, "-I", str(TOOL), *map(str, args)],
                          text=True, capture_output=True, check=check)


def sections(path):
    data = Path(path).read_bytes()
    if data[:6] != b"HLSN1\n":
        raise AssertionError("missing HLSN1 header")
    at = 6
    result = []
    while at < len(data):
        (count,) = struct.unpack_from(">I", data, at)
        at += 4
        if count != 1:
            raise AssertionError(f"unexpected cell count: {count}")
        if data[at] != 0:
            raise AssertionError("unexpected section tag")
        at += 1
        (passage_size,) = struct.unpack_from(">I", data, at)
        at += 4
        passage = data[at:at + passage_size]
        at += passage_size
        (target_size,) = struct.unpack_from(">I", data, at)
        at += 4
        target = data[at:at + target_size]
        at += target_size
        result.append((passage, target))
    if at != len(data):
        raise AssertionError("trailing HLSN1 bytes")
    return result


def write(path, content):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(content.encode("utf-8") if isinstance(content, str) else content)


def commit(repo, message):
    subprocess.run(["git", "-C", str(repo), "add", "-A"], check=True,
                   capture_output=True)
    subprocess.run(["git", "-C", str(repo), "-c", "user.name=Test",
                    "-c", "user.email=test@example.invalid", "commit", "-m", message],
                   check=True, capture_output=True)
    return subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"],
                                   text=True).strip()


def init_repo(root):
    repo = Path(root) / "source"
    repo.mkdir()
    subprocess.run(["git", "-C", str(repo), "init", "-q"], check=True)
    (repo / ".local").mkdir()
    write(repo / "AGENTS.md", "# Agent guide\n\nA synthetic root paragraph.\n")
    write(repo / "CLAUDE.md", "# Claude guide\n\nAnother root paragraph.\n")
    write(repo / "docs" / "guide.md",
          "# Guide\n\n## Scope\n\nFirst line\nwrapped line.\n\n"
          "- first item\n- second item\n\n"
          "```lean\nexample := by\n\n  exact True.intro\n# code heading\n```\n\n"
          "| a | b |\n|---|---|\n| x | y |\n\n"
          "    indented code\n\n"
          "## Next\n\nLast paragraph.\n")
    write(repo / "docs" / "nested" / "not-selected.md", "# Nested\n\nNested prose.\n")
    write(repo / "docs" / "nested" / "deeper" / "kept.md", "# Deep\n\nDeep prose.\n")
    write(repo / "docs" / "heading-transition.md",
          "# Transition\nBefore heading.\n## Next\nAfter heading.\n")
    write(repo / "docs" / "comments.md",
          "<!--\n# fake title\n\n-->\n# Comment handling\n\nBefore.\n\n"
          "<!--\n# kept comment text\n\n## also kept\n-->\n\nAfter.\n")
    write(repo / "docs" / "comment-fence.md",
          "# T\n\n<!--\n```\n-->\n\n## S\nbody\n")
    write(repo / "docs" / "fenced-title.md",
          "Intro.\n\n```\n# code example\n```not-a-close\n# still code\n```\n")
    write(repo / "docs" / "unclosed.md",
          "# Unclosed\n\n## Code\n\n```lean\n\n# retained code heading\n\nlast line\n")
    write(repo / "docs" / "atlas" / "README.md",
          "# Expression atlas\n\n## Shards\n\n"
          "| File | Subject |\n|---|---|\n| `objects.tsv` | object rows |\n")
    write(repo / "docs" / "atlas" / "objects.tsv",
          b"object.one\tA => B\nobject.two\tC => D\r\n")
    write(repo / "research" / "records" / "lesson.md", "# Lesson\n\nPublic record.\n")
    write(repo / "research" / "records" / "topic" / "nested.md",
          "# Nested record\n\nNested public record.\n")
    # These are synthetic marker files at excluded path shapes, never real source bodies.
    write(repo / "research" / "records" / "receipts" / "receipt.md",
          "SYNTHETIC EXCLUDED RECEIPT\n")
    write(repo / "research" / "records" / "topic_receipts" / "receipt.md",
          "SYNTHETIC EXCLUDED RECEIPT SUFFIX\n")
    for day in range(3, 7):
        write(repo / "research" / "records" / "2026-09-06_portable_evidence" /
              f"2026-09-0{day}.md", "SYNTHETIC EXCLUDED EVALUATION MARKER\n")
    return repo, commit(repo, "synthetic pinned public corpus")


class CorpusFraming(unittest.TestCase):
    def test_front_matter_is_verbatim_title_and_never_a_target(self):
        for ending in (b"\n", b"\r\n", b"\r"):
            with self.subTest(line_ending=ending):
                front_matter = ending.join((
                    b"---", b"name: Synthetic note", b"description: Boundary fixture",
                    b"", b"# Metadata is not an H1", b"```not-a-body-fence", b"---", b""))
                first = b"First body line." + ending + b"Wrapped body line." + ending
                second = b"- first item" + ending + b"- second item" + ending
                heading = b"## Scope" + ending
                last = b"Last body paragraph." + ending
                data = (front_matter + ending + first + ending + second + ending +
                        heading + last)
                expected = [(front_matter, b"", first),
                            (front_matter, b"", second),
                            (front_matter, b"## Scope", last)]
                self.assertEqual(list(frame_corpus.paragraphs(data)), expected)
                passages = [frame_corpus._passage(title, path)
                            for title, path, _ in expected]
                self.assertTrue(all(passage.startswith(front_matter) for passage in passages))
                lines = frame_corpus._lines(data)
                _, _, headings, _, _ = frame_corpus._markdown_structure(lines)
                self.assertEqual(list(headings.values()), [(2, b"## Scope")])
                _, front_matter_lines = frame_corpus._front_matter(lines)
                heading_octets = len(front_matter) + sum(len(lines[i]) for i in headings)
                blank_octets = sum(len(line) for i, line in enumerate(lines)
                                   if i >= front_matter_lines and
                                   not frame_corpus._line_content(line).strip())
                target_octets = sum(len(target) for _, _, target in expected)
                self.assertEqual(len(data), heading_octets + blank_octets + target_octets)

        mixed = b"---\r\nname: Mixed endings\n---\r\n"
        self.assertEqual(list(frame_corpus.paragraphs(mixed + b"First.\n\nSecond.\r\n")), [
            (mixed, b"", b"First.\n"), (mixed, b"", b"Second.\r\n")])
        self.assertEqual(list(frame_corpus.paragraphs(mixed + b"# Body heading\nBody.\n")), [
            (mixed, b"# Body heading", b"Body.\n")])
        self.assertEqual(list(frame_corpus.paragraphs(b"--- \n\nBody.\n")), [
            (b"--- ", b"", b"Body.\n")])

    def test_unclosed_front_matter_is_a_typed_refusal_without_output(self):
        invalid = b"---\r\nname: Unclosed\n--- \r\n\nBody.\n"
        with self.assertRaisesRegex(ValueError, "front matter has no closing --- line"):
            list(frame_corpus.paragraphs(invalid))
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            repo = root / "source"
            repo.mkdir()
            subprocess.run(["git", "-C", str(repo), "init", "-q"], check=True)
            write(repo / "AGENTS.md", invalid)
            commit_id = commit(repo, "synthetic unclosed front matter")
            out_dir = repo / ".local" / "bad-front-matter"
            result = run("learn", "--repo", repo, "--commit", commit_id,
                         "--out-dir", out_dir, check=False)
            self.assertEqual(result.returncode, 2)
            self.assertIn("front matter has no closing --- line", result.stderr)
            self.assertFalse(out_dir.exists())

    def test_learning_is_pinned_verbatim_blocks_then_private_slice(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            repo, commit_id = init_repo(root)
            # Dirty source differs from the declared commit; the tool must read pinned blobs.
            write(repo / "docs" / "guide.md", "# Dirty replacement\n\nDo not frame this.\n")
            private_root = root / "private"
            private_root.mkdir()
            private_text = b"# Private note\n\nPrivate paragraph\r\n"
            write(private_root / "note.md", private_text)
            front_matter = b"---\r\nname: Synthetic concept\ndescription: No H1\r\n---\r\n"
            concept_text = front_matter + b"\r\nFirst concept block.\r\n\r\nSecond block.\n"
            write(private_root / "concept.md", concept_text)
            private_manifest = root / "private-input.json"
            private_manifest.write_text(json.dumps({"files": [{
                "path": "note.md", "sha256": hashlib.sha256(private_text).hexdigest()}, {
                "path": "concept.md", "sha256": hashlib.sha256(concept_text).hexdigest()}]}))
            out_dir = repo / ".local" / "framed"
            result = run("learn", "--repo", repo, "--commit", commit_id,
                         "--out-dir", out_dir, "--private-root", private_root,
                         "--private-manifest", private_manifest)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("sections=30 public_sections=27 private_sections=3", result.stdout)
            framed = sections(out_dir / "learn.hlsn")
            self.assertEqual(framed, [
                (b"# Agent guide", b"A synthetic root paragraph.\n"),
                (b"# Claude guide", b"Another root paragraph.\n"),
                (b"# Expression atlas\n## Shards",
                 b"| File | Subject |\n|---|---|\n| `objects.tsv` | object rows |\n"),
                (b"# Expression atlas\nobjects.tsv", b"object.one\tA => B\n"),
                (b"# Expression atlas\nobjects.tsv", b"object.two\tC => D\r\n"),
                (b"# T", b"<!--\n```\n-->\n"),
                (b"# T\n## S", b"body\n"),
                (b"# Comment handling", b"<!--\n# fake title\n"),
                (b"# Comment handling", b"-->\n"),
                (b"# Comment handling", b"Before.\n"),
                (b"# Comment handling", b"<!--\n# kept comment text\n"),
                (b"# Comment handling", b"## also kept\n-->\n"),
                (b"# Comment handling", b"After.\n"),
                (b"Intro.", b"```\n# code example\n```not-a-close\n# still code\n```\n"),
                (b"# Guide\n## Scope", b"First line\nwrapped line.\n"),
                (b"# Guide\n## Scope", b"- first item\n- second item\n"),
                (b"# Guide\n## Scope",
                 b"```lean\nexample := by\n\n  exact True.intro\n# code heading\n```\n"),
                (b"# Guide\n## Scope", b"| a | b |\n|---|---|\n| x | y |\n"),
                (b"# Guide\n## Scope", b"    indented code\n"),
                (b"# Guide\n## Next", b"Last paragraph.\n"),
                (b"# Transition", b"Before heading.\n"),
                (b"# Transition\n## Next", b"After heading.\n"),
                (b"# Deep", b"Deep prose.\n"),
                (b"# Nested", b"Nested prose.\n"),
                (b"# Unclosed\n## Code",
                 b"```lean\n\n# retained code heading\n\nlast line\n"),
                (b"# Lesson", b"Public record.\n"),
                (b"# Nested record", b"Nested public record.\n"),
                (b"# Private note", b"Private paragraph\r\n"),
                (front_matter, b"First concept block.\r\n"),
                (front_matter, b"Second block.\n"),
            ])
            manifest = json.loads((out_dir / "public-manifest.json").read_text())
            paths = [entry["path"] for entry in manifest["files"]]
            self.assertEqual(paths, [
                "AGENTS.md", "CLAUDE.md", "docs/atlas/README.md",
                "docs/atlas/objects.tsv", "docs/comment-fence.md", "docs/comments.md",
                "docs/fenced-title.md", "docs/guide.md",
                "docs/heading-transition.md", "docs/nested/deeper/kept.md",
                "docs/nested/not-selected.md", "docs/unclosed.md", "research/records/lesson.md",
                "research/records/topic/nested.md",
            ])
            self.assertTrue(all(set(entry) == {"path", "blob_id"}
                                for entry in manifest["files"]))
            self.assertEqual(manifest["commit"], commit_id)
            private_written = json.loads((out_dir / "private-manifest.json").read_text())
            self.assertEqual(private_written, {"files": [{
                "path": "note.md", "sha256": hashlib.sha256(private_text).hexdigest()}, {
                "path": "concept.md", "sha256": hashlib.sha256(concept_text).hexdigest()}]})
            framed_bytes = (out_dir / "learn.hlsn").read_bytes()
            self.assertNotIn(b"SYNTHETIC EXCLUDED", framed_bytes)
            self.assertNotIn(b"Dirty replacement", framed_bytes)

    def test_release_uses_title_and_exact_first_block_for_unseen_blob(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            repo, learning_commit = init_repo(root)
            learn_dir = repo / ".local" / "learn"
            result = run("learn", "--repo", repo, "--commit", learning_commit,
                         "--out-dir", learn_dir)
            self.assertEqual(result.returncode, 0, result.stderr)
            record = "research/records/topic/unseen.md"
            write(repo / record,
                  "# Unseen record\n\nFirst paragraph.\r\nSecond line.\r\n\nSecond paragraph.\n")
            release_commit = commit(repo, "add unseen record")
            release_dir = repo / ".local" / "release"
            result = run("release", "--repo", repo, "--commit", release_commit,
                         "--learn-manifest", learn_dir / "public-manifest.json",
                         "--record", record, "--out-dir", release_dir)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(sections(release_dir / "release.hlsn"), [
                (b"# Unseen record\nFirst paragraph.\r\nSecond line.\r\n", b"")])
            release_manifest = json.loads((release_dir / "release-manifest.json").read_text())
            self.assertEqual(release_manifest["files"][0]["path"], record)

    def test_release_fails_closed_on_learned_or_incomplete_manifest(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            repo, learning_commit = init_repo(root)
            learn_dir = repo / ".local" / "learn"
            result = run("learn", "--repo", repo, "--commit", learning_commit,
                         "--out-dir", learn_dir)
            self.assertEqual(result.returncode, 0, result.stderr)
            result = run("release", "--repo", repo, "--commit", learning_commit,
                         "--learn-manifest", learn_dir / "public-manifest.json",
                         "--record", "research/records/lesson.md",
                         "--out-dir", repo / ".local" / "bad-release", check=False)
            self.assertEqual(result.returncode, 2)
            self.assertIn("release record path was learned", result.stderr)
            self.assertFalse((repo / ".local" / "bad-release").exists())

            renamed_record = "research/records/renamed-lesson.md"
            write(repo / renamed_record, (repo / "research/records/lesson.md").read_bytes())
            renamed_commit = commit(repo, "copy learned blob to unseen path")
            result = run("release", "--repo", repo, "--commit", renamed_commit,
                         "--learn-manifest", learn_dir / "public-manifest.json",
                         "--record", renamed_record,
                         "--out-dir", repo / ".local" / "bad-release-blob", check=False)
            self.assertEqual(result.returncode, 2)
            self.assertIn("release record blob was included in the learning manifest", result.stderr)
            self.assertFalse((repo / ".local" / "bad-release-blob").exists())

            private_style = root / "private-style-manifest.json"
            private_style.write_text(json.dumps({"files": [{
                "path": "lesson.md", "sha256": "0" * 64}]}))
            result = run("release", "--repo", repo, "--commit", learning_commit,
                         "--learn-manifest", private_style,
                         "--record", "research/records/lesson.md",
                         "--out-dir", repo / ".local" / "bad-release-private", check=False)
            self.assertEqual(result.returncode, 2)
            self.assertIn("public manifest with commit and files", result.stderr)
            self.assertFalse((repo / ".local" / "bad-release-private").exists())

            public_manifest = json.loads((learn_dir / "public-manifest.json").read_text())
            subset = root / "release-style-manifest.json"
            subset.write_text(json.dumps({"commit": learning_commit,
                                          "files": [public_manifest["files"][0]]}))
            result = run("release", "--repo", repo, "--commit", learning_commit,
                         "--learn-manifest", subset,
                         "--record", "research/records/lesson.md",
                         "--out-dir", repo / ".local" / "bad-release-subset", check=False)
            self.assertEqual(result.returncode, 2)
            self.assertIn("complete public tree", result.stderr)
            self.assertFalse((repo / ".local" / "bad-release-subset").exists())

    def test_release_refuses_edited_learned_path_without_output(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            repo, learning_commit = init_repo(root)
            learn_dir = repo / ".local" / "learn"
            result = run("learn", "--repo", repo, "--commit", learning_commit,
                         "--out-dir", learn_dir)
            self.assertEqual(result.returncode, 0, result.stderr)
            record = "research/records/lesson.md"
            learned_blob = subprocess.check_output(
                ["git", "-C", str(repo), "rev-parse", f"{learning_commit}:{record}"]).strip()
            write(repo / record, "# Edited lesson\n\nChanged body at the learned path.\n")
            edited_commit = commit(repo, "edit learned record")
            edited_blob = subprocess.check_output(
                ["git", "-C", str(repo), "rev-parse", f"{edited_commit}:{record}"]).strip()
            self.assertNotEqual(learned_blob, edited_blob)
            out_dir = repo / ".local" / "bad-edited-release"
            result = run("release", "--repo", repo, "--commit", edited_commit,
                         "--learn-manifest", learn_dir / "public-manifest.json",
                         "--record", record, "--out-dir", out_dir, check=False)
            self.assertEqual(result.returncode, 2)
            self.assertIn(f"release record path was learned: {record}", result.stderr)
            self.assertFalse(out_dir.exists())

    def test_empty_public_and_nonroot_repo_invocations_fail_closed(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            repo, commit_id = init_repo(root)
            for invalid_repo in (repo / "docs", repo / ".git"):
                result = run("learn", "--repo", invalid_repo, "--commit", commit_id,
                             "--out-dir", repo / ".local" / "invalid-root", check=False)
                self.assertEqual(result.returncode, 2)
                self.assertIn("root of a Git working tree", result.stderr)
                self.assertFalse((repo / ".local" / "invalid-root").exists())
            result = run("learn", "--repo", repo, "--commit", commit_id,
                         "--out-dir", root / "outside", check=False)
            self.assertEqual(result.returncode, 2)
            self.assertIn("inside source repository .local", result.stderr)

            empty_root = root / "title-only-source"
            empty_root.mkdir()
            empty_repo = empty_root / "source"
            empty_repo.mkdir()
            subprocess.run(["git", "-C", str(empty_repo), "init", "-q"], check=True)
            (empty_repo / ".local").mkdir()
            write(empty_repo / "AGENTS.md", "# Title only\n")
            title_only_commit = commit(empty_repo, "title only")
            result = run("learn", "--repo", empty_repo, "--commit", title_only_commit,
                         "--out-dir", empty_repo / ".local" / "empty", check=False)
            self.assertEqual(result.returncode, 2)
            self.assertIn("no public sections", result.stderr)
            self.assertFalse((empty_repo / ".local" / "empty").exists())


if __name__ == "__main__":
    unittest.main()
