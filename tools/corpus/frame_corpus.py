"""Frame the frozen Holonics corpus as HLSN1 sections.

Learning reads only the declared Git commit, not the working tree. It selects
``CLAUDE.md`` and ``AGENTS.md``, all ``docs/**/*.md``, direct
``docs/atlas/*.tsv`` shards, and all ``research/records/**/*.md`` except paths
with a segment ending in ``receipts`` and the four imported-evaluation records
named below. Excluded record blobs are filtered from Git tree metadata before
any blob is read.

Markdown targets are exact block bytes from the blob, including line endings.
A block is a maximal nonblank-line run; a fenced block is kept intact, including
blank lines through a matching closer or EOF. Heading lines update the literal
heading path and are omitted from targets; every other kind of block is retained
without grammar filtering. Leading front matter, delimited by exact ``---``
lines, is the verbatim title in every passage and is omitted from targets.
An opening delimiter without a closing delimiter is refused. Each atlas TSV row
is an exact-byte target, with the atlas README title and its listed shard filename
as passage context.

Release checks that a record path and blob are absent from the complete frozen
public manifest. The caller/design must also establish subject-level unseenness,
including overlap with any optional private notes.

Optional private Markdown may be appended after the public slice with its own
path/SHA-256 manifest. It is a private-laboratory output and must not be
published. No source text or HLSN output is written outside the repository's
``.local`` directory.

Usage:
  python3 -I frame_corpus.py learn --repo REPO --commit COMMIT --out-dir .local/corpus
  python3 -I frame_corpus.py release --repo REPO --commit COMMIT \\
      --learn-manifest .local/corpus/public-manifest.json \\
      --record research/records/UNSEEN.md --out-dir .local/release
"""

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import struct
import subprocess
import sys


MAGIC = b"HLSN1\n"
REPOSITORY_ROOT = Path(__file__).resolve().parents[2]
HEADING = re.compile(rb"^ {0,3}(#{1,6})(?:[ \t]+(.*)|[ \t]*)$")
FENCE = re.compile(rb"^ {0,3}(`{3,}|~{3,})")
FENCE_CLOSER = re.compile(rb"^ {0,3}(`+|~+)[ \t]*$")
ATLAS_SHARD = re.compile(rb"^\|[ \t]*`([^`]+\.tsv)`[ \t]*\|")
HEX_OBJECT_ID = re.compile(r"(?:[0-9a-f]{40}|[0-9a-f]{64})")
EXCLUDED_EVALUATION_RECORDS = frozenset(
    f"research/records/2026-09-06_portable_evidence/2026-09-0{day}.md"
    for day in range(3, 7)
)


def _git(repository, *args, input_bytes=None):
    return subprocess.run(
        ["git", "-C", str(repository), *args], check=True, capture_output=True,
        input=input_bytes,
    ).stdout


def _repository_root(repository):
    candidate = Path(repository).resolve()
    try:
        root = Path(_git(candidate, "rev-parse", "--show-toplevel").decode("utf-8").strip()).resolve()
    except (OSError, subprocess.CalledProcessError, UnicodeDecodeError):
        raise ValueError("--repo must be the root of a Git working tree") from None
    if candidate != root:
        raise ValueError("--repo must be the root of a Git working tree")
    return root


def _resolve_commit(repository, revision):
    resolved = _git(repository, "rev-parse", "--verify", "--end-of-options",
                    f"{revision}^{{commit}}").strip()
    return resolved.decode("ascii")


def _eligible_record_path(path):
    if not path.startswith("research/records/") or not path.endswith(".md"):
        return False
    if path in EXCLUDED_EVALUATION_RECORDS:
        return False
    segments = path.split("/")
    return not any(segment.endswith("receipts") for segment in segments)


def _eligible_public_path(path):
    if path in ("CLAUDE.md", "AGENTS.md"):
        return True
    if path.startswith("docs/") and path.endswith(".md"):
        return True
    if (path.startswith("docs/atlas/") and path.count("/") == 2 and
            path.endswith(".tsv")):
        return True
    return _eligible_record_path(path)


def _tree_files(repository, commit):
    entries = {}
    raw = _git(repository, "ls-tree", "-r", "-z", commit, "--")
    for item in raw.split(b"\0"):
        if not item:
            continue
        metadata, raw_path = item.split(b"\t", 1)
        mode, object_type, object_id = metadata.split()
        if object_type != b"blob" or mode in (b"120000", b"160000"):
            continue
        path = raw_path.decode("utf-8")
        if _eligible_public_path(path):
            entries[path] = object_id.decode("ascii")
    return entries


def _blob(repository, blob_id):
    return _git(repository, "cat-file", "blob", blob_id)


def _line_content(line):
    if line.endswith(b"\r\n"):
        return line[:-2]
    if line.endswith((b"\n", b"\r")):
        return line[:-1]
    return line


def _front_matter(lines):
    """Return the exact leading front matter and its line count, if present."""
    if not lines or _line_content(lines[0]) != b"---":
        return None, 0
    for index, line in enumerate(lines[1:], 1):
        if _line_content(line) == b"---":
            return b"".join(lines[:index + 1]), index + 1
    raise ValueError("Markdown front matter has no closing --- line")


def _heading(line):
    match = HEADING.match(line)
    if not match:
        return None
    return len(match.group(1)), _line_content(line)


def _fence_closes(content, marker, width):
    match = FENCE_CLOSER.match(content)
    return bool(match and match.group(1)[0:1] == marker and len(match.group(1)) >= width)


def _advance_html_comment(content, in_comment):
    """Track HTML comment delimiters across lines without changing source bytes."""
    position = 0
    while True:
        if in_comment:
            close = content.find(b"-->", position)
            if close < 0:
                return True
            position = close + 3
            in_comment = False
        else:
            opening = content.find(b"<!--", position)
            if opening < 0:
                return False
            position = opening + 4
            in_comment = True


def _markdown_structure(lines):
    """Return the title/index and headings outside front matter, fences and comments."""
    headings = {}
    fence_starts = {}
    fence_closers = set()
    title, front_matter_lines = _front_matter(lines)
    title_index = None
    first_plain = None
    fence_marker = None
    fence_width = 0
    in_html_comment = False

    for index, line in enumerate(lines):
        if index < front_matter_lines:
            continue
        content = _line_content(line)
        if fence_marker is not None:
            if _fence_closes(content, fence_marker, fence_width):
                fence_closers.add(index)
                fence_marker = None
                fence_width = 0
            continue
        if in_html_comment:
            in_html_comment = _advance_html_comment(content, True)
            continue

        fence_match = FENCE.match(content)
        if fence_match:
            fence = fence_match.group(1)
            fence_marker = fence[:1]
            fence_width = len(fence)
            fence_starts[index] = (fence_marker, fence_width)
            continue

        heading = _heading(content)
        if heading:
            headings[index] = heading
            if heading[0] == 1 and title is None:
                title, title_index = heading[1], index
        if first_plain is None and content.strip() and b"<!--" not in content:
            first_plain = (content, index)
        in_html_comment = _advance_html_comment(content, False)

    if title is not None:
        return title, title_index, headings, fence_starts, fence_closers
    if first_plain is not None:
        return first_plain[0], first_plain[1], headings, fence_starts, fence_closers
    raise ValueError("Markdown source has no title line outside fenced code or HTML comments")


def _lines(data):
    return data.splitlines(keepends=True)


def _title_and_index(lines):
    """Find leading front matter, an H1, or a plain line; blocks have no index."""
    title, title_index, _, _, _ = _markdown_structure(lines)
    return title, title_index


def _blocks(lines, fence_starts, fence_closers):
    """Yield (kind, indexed_lines), preserving source line endings exactly."""
    current = []
    fence_marker = None
    fence_width = 0

    for index, line in enumerate(lines):
        content = _line_content(line)
        if fence_marker is not None:
            current.append((index, line))
            if index in fence_closers:
                yield "fence", current
                current = []
                fence_marker = None
                fence_width = 0
            continue
        if index in fence_starts:
            if current:
                yield "text", current
            current = [(index, line)]
            fence_marker, fence_width = fence_starts[index]
            continue
        if not content.strip():
            if current:
                yield "text", current
                current = []
            continue
        current.append((index, line))

    if current:
        yield ("fence" if fence_marker is not None else "text"), current


def _document_sections(data):
    """Yield (title, heading_path, exact block bytes) for non-heading blocks."""
    lines = _lines(data)
    if not lines and data:
        lines = [data]
    title, title_index, headings, fence_starts, fence_closers = _markdown_structure(lines)
    _, front_matter_lines = _front_matter(lines)
    heading_stack = []

    def current_path():
        return b"\n".join(line for _, line in heading_stack)

    for kind, indexed_lines in _blocks(lines, fence_starts, fence_closers):
        if kind == "fence":
            yield title, current_path(), b"".join(line for _, line in indexed_lines)
            continue
        target = []
        for index, line in indexed_lines:
            if index < front_matter_lines:
                continue
            heading = headings.get(index)
            if heading:
                if target:
                    yield title, current_path(), b"".join(target)
                    target = []
                if index == title_index:
                    heading_stack.clear()
                    continue
                level, heading_line = heading
                while heading_stack and heading_stack[-1][0] >= level:
                    heading_stack.pop()
                heading_stack.append((level, heading_line))
                continue
            if index == title_index:
                if target:
                    yield title, current_path(), b"".join(target)
                    target = []
                continue
            target.append(line)
        if target:
            yield title, current_path(), b"".join(target)


def _atlas_metadata(repository, entries):
    readme_path = "docs/atlas/README.md"
    if readme_path not in entries:
        raise ValueError("atlas README is required when framing atlas TSV shards")
    readme = _blob(repository, entries[readme_path])
    title, _ = _title_and_index(_lines(readme))
    shards = {}
    for line in _lines(readme):
        match = ATLAS_SHARD.match(_line_content(line))
        if match:
            filename = match.group(1).decode("utf-8")
            shards[filename] = filename.encode("utf-8")
    return title, shards


def paragraphs(data):
    """Compatibility helper yielding exact Markdown (title, path, block) tuples."""
    yield from _document_sections(data)


def _safe_output_dir(out_dir, repository_root):
    local_root = Path(repository_root) / ".local"
    if local_root.is_symlink():
        raise ValueError("repository .local must not be a symlink")
    local_root = local_root.resolve()
    out_dir = Path(out_dir)
    if not out_dir.is_absolute():
        out_dir = Path(repository_root) / out_dir
    out_dir = out_dir.resolve()
    try:
        out_dir.relative_to(local_root)
    except ValueError:
        raise ValueError("corpus output must be inside source repository .local") from None
    if out_dir == local_root:
        raise ValueError("corpus output must be a new directory below .local")
    return out_dir


def _create_output_dir(out_dir):
    out_dir.parent.mkdir(parents=True, exist_ok=True)
    out_dir.mkdir(parents=False, exist_ok=False)


def _write_sections(path, sections):
    count = 0
    with path.open("xb") as output:
        output.write(MAGIC)
        for passage, target in sections:
            output.write(struct.pack(">I", 1))
            output.write(b"\x00")
            output.write(struct.pack(">I", len(passage)))
            output.write(passage)
            output.write(struct.pack(">I", len(target)))
            output.write(target)
            count += 1
        output.flush()
    return count


def _passage(title, heading_path):
    return b"\n".join((title, heading_path)) if heading_path else title


def _public_manifest(commit, entries):
    return {"commit": commit,
            "files": [{"path": path, "blob_id": entries[path]} for path in sorted(entries)]}


def _write_json(path, value):
    with path.open("x", encoding="utf-8", newline="\n") as output:
        json.dump(value, output, ensure_ascii=False, sort_keys=True, indent=2)
        output.write("\n")


def _public_sections(repository, entries):
    tsv_paths = [path for path in entries if path.startswith("docs/atlas/") and path.endswith(".tsv")]
    atlas_title, atlas_shards = _atlas_metadata(repository, entries) if tsv_paths else (None, {})
    for path in sorted(entries):
        blob = _blob(repository, entries[path])
        if path in tsv_paths:
            filename = path.rsplit("/", 1)[-1]
            heading_path = atlas_shards.get(filename)
            if heading_path is None:
                raise ValueError(f"atlas README does not list TSV shard {filename}")
            for row in _lines(blob):
                yield _passage(atlas_title, heading_path), row
            continue
        for title, heading_path, target in _document_sections(blob):
            yield _passage(title, heading_path), target


def _private_entries(manifest_path, private_root):
    manifest = json.loads(Path(manifest_path).read_text(encoding="utf-8"))
    if not isinstance(manifest, dict) or set(manifest) != {"files"} or \
            not isinstance(manifest["files"], list):
        raise ValueError("private manifest must contain only a files array")
    root = Path(private_root).resolve()
    result = []
    seen = set()
    for entry in manifest["files"]:
        if not isinstance(entry, dict) or set(entry) != {"path", "sha256"} or \
                not isinstance(entry["path"], str) or \
                not isinstance(entry["sha256"], str) or \
                not re.fullmatch(r"[0-9a-f]{64}", entry["sha256"]):
            raise ValueError("private file entry must contain a path and 64-hex SHA-256")
        relative = PurePosixPath(entry["path"])
        if relative.is_absolute() or ".." in relative.parts or not str(relative).endswith(".md"):
            raise ValueError(f"invalid private Markdown path: {entry['path']!r}")
        if entry["path"] in seen:
            raise ValueError(f"duplicate private path: {entry['path']}")
        seen.add(entry["path"])
        candidate = root
        for part in relative.parts:
            candidate = candidate / part
            if candidate.is_symlink():
                raise ValueError(f"private input path traverses a symlink: {entry['path']}")
        path = candidate.resolve()
        try:
            path.relative_to(root)
        except ValueError:
            raise ValueError("private input path escapes private root") from None
        if not path.is_file():
            raise ValueError(f"private input is not a regular file: {entry['path']}")
        content = path.read_bytes()
        digest = hashlib.sha256(content).hexdigest()
        if digest != entry["sha256"]:
            raise ValueError(f"private file checksum mismatch: {entry['path']}")
        result.append({"path": entry["path"], "sha256": digest, "content": content})
    return result


def _private_sections(entries):
    for entry in entries:
        for title, heading_path, target in _document_sections(entry["content"]):
            yield _passage(title, heading_path), target


def frame_learning(repository, commit_ref, out_dir, private_manifest=None, private_root=None):
    repository = _repository_root(repository)
    commit = _resolve_commit(repository, commit_ref)
    entries = _tree_files(repository, commit)
    if not entries:
        raise ValueError("the selected commit contains no eligible public files")
    if bool(private_manifest) != bool(private_root):
        raise ValueError("--private-manifest and --private-root must be provided together")
    private = _private_entries(private_manifest, private_root) if private_manifest else []
    out_dir = _safe_output_dir(out_dir, repository)
    _create_output_dir(out_dir)
    try:
        public_count = [0]
        private_count = [0]

        def all_sections():
            for section in _public_sections(repository, entries):
                public_count[0] += 1
                yield section
            for section in _private_sections(private):
                private_count[0] += 1
                yield section

        total_count = _write_sections(out_dir / "learn.hlsn", all_sections())
        if public_count[0] == 0:
            raise ValueError("selected commit contains no public sections")
        _write_json(out_dir / "public-manifest.json", _public_manifest(commit, entries))
        if private_manifest:
            _write_json(out_dir / "private-manifest.json", {
                "files": [{"path": entry["path"], "sha256": entry["sha256"]}
                          for entry in private],
            })
    except BaseException:
        for path in out_dir.iterdir():
            path.unlink()
        out_dir.rmdir()
        raise
    return total_count, public_count[0], private_count[0], out_dir


def _load_learning_manifest(path, repository):
    manifest = json.loads(Path(path).read_text(encoding="utf-8"))
    if not isinstance(manifest, dict) or set(manifest) != {"commit", "files"} or \
            not isinstance(manifest["commit"], str) or \
            not HEX_OBJECT_ID.fullmatch(manifest["commit"]) or \
            not isinstance(manifest["files"], list):
        raise ValueError("learning manifest must be a public manifest with commit and files")
    manifest_entries = {}
    for entry in manifest["files"]:
        if not isinstance(entry, dict) or set(entry) != {"path", "blob_id"} or \
                not isinstance(entry["path"], str) or not _eligible_public_path(entry["path"]) or \
                not isinstance(entry["blob_id"], str) or \
                not HEX_OBJECT_ID.fullmatch(entry["blob_id"]):
            raise ValueError("learning manifest contains an invalid public path/blob entry")
        if entry["path"] in manifest_entries:
            raise ValueError("learning manifest contains a duplicate public path")
        manifest_entries[entry["path"]] = entry["blob_id"]
    commit = _resolve_commit(repository, manifest["commit"])
    if commit != manifest["commit"]:
        raise ValueError("learning manifest commit must be a full canonical object ID")
    complete_entries = _tree_files(repository, commit)
    if not complete_entries or manifest_entries != complete_entries:
        raise ValueError("learning manifest does not match the complete public tree at its commit")
    return manifest_entries


def _validate_record_paths(paths):
    seen = set()
    for path in paths:
        if not isinstance(path, str) or not _eligible_record_path(path):
            raise ValueError(f"release record must be an eligible records Markdown file: {path}")
        if path in seen:
            raise ValueError(f"duplicate release record path: {path}")
        seen.add(path)


def frame_release(repository, commit_ref, learning_manifest, records, out_dir):
    repository = _repository_root(repository)
    commit = _resolve_commit(repository, commit_ref)
    available = _tree_files(repository, commit)
    _validate_record_paths(records)
    learned_entries = _load_learning_manifest(learning_manifest, repository)
    learned_blobs = set(learned_entries.values())
    selected = []
    for record in records:
        if record in learned_entries:
            raise ValueError(f"release record path was learned: {record}")
        blob_id = available.get(record)
        if blob_id is None:
            raise ValueError(f"release record is absent from selected commit: {record}")
        if blob_id in learned_blobs:
            raise ValueError(f"release record blob was included in the learning manifest: {record}")
        parsed = next(_document_sections(_blob(repository, blob_id)), None)
        if parsed is None:
            raise ValueError(f"release record has no non-heading block: {record}")
        title, _, first_block = parsed
        selected.append((record, blob_id, b"\n".join((title, first_block))))
    if not selected:
        raise ValueError("at least one --record is required")
    out_dir = _safe_output_dir(out_dir, repository)
    _create_output_dir(out_dir)
    try:
        count = _write_sections(out_dir / "release.hlsn",
                                ((passage, b"") for _, _, passage in selected))
        _write_json(out_dir / "release-manifest.json", {
            "commit": commit,
            "files": [{"path": record, "blob_id": blob_id}
                      for record, blob_id, _ in selected],
        })
    except BaseException:
        for path in out_dir.iterdir():
            path.unlink()
        out_dir.rmdir()
        raise
    return count, out_dir


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    learn = commands.add_parser("learn", help="frame pinned public corpus blocks")
    learn.add_argument("--repo", required=True)
    learn.add_argument("--commit", required=True)
    learn.add_argument("--out-dir", required=True)
    learn.add_argument("--private-manifest")
    learn.add_argument("--private-root")
    release = commands.add_parser("release", help="frame unseen record first blocks")
    release.add_argument("--repo", required=True)
    release.add_argument("--commit", required=True)
    release.add_argument("--learn-manifest", required=True)
    release.add_argument("--record", action="append", required=True)
    release.add_argument("--out-dir", required=True)
    args = parser.parse_args(argv)
    if args.command == "learn":
        count, public_count, private_count, out_dir = frame_learning(
            args.repo, args.commit, args.out_dir, args.private_manifest, args.private_root)
        print(f"sections={count} public_sections={public_count} private_sections={private_count} "
              f"output={out_dir / 'learn.hlsn'} "
              f"manifest={out_dir / 'public-manifest.json'}")
    else:
        count, out_dir = frame_release(
            args.repo, args.commit, args.learn_manifest, args.record, args.out_dir)
        print(f"sections={count} output={out_dir / 'release.hlsn'} "
              f"manifest={out_dir / 'release-manifest.json'}")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, ValueError, subprocess.CalledProcessError, json.JSONDecodeError) as error:
        print(f"frame_corpus: {error}", file=sys.stderr)
        raise SystemExit(2)
