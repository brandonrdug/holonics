"""Fetch the opaque official QMNIST test files into .local.

The two resources are the files selected by the upstream QMNIST loader for
``what='test'``. They remain compressed and are never decoded here. The
file-level manifest deliberately contains no per-example data.

Usage: python3 -I fetch_qmnist.py [--out-dir .local/qmnist-test]
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import tempfile
from urllib.request import urlopen


REPOSITORY_ROOT = Path(__file__).resolve().parents[2]
INDEX_RANGE = {"start_inclusive": 10_000, "end_inclusive": 59_999}
OFFICIAL_TEST_URLS = (
    "https://raw.githubusercontent.com/facebookresearch/qmnist/master/"
    "qmnist-test-images-idx3-ubyte.gz",
    "https://raw.githubusercontent.com/facebookresearch/qmnist/master/"
    "qmnist-test-labels-idx2-int.gz",
)
# File-level MD5 values published by the pinned torchvision QMNIST resource
# table. This is only an opaque compressed-file integrity check, never a
# per-digit digest: https://github.com/pytorch/vision/blob/824e8c8726b65fd9d5abdc9702f81c2b0c4c0dc8/torchvision/datasets/mnist.py#L386-L395
OFFICIAL_TEST_MD5 = {
    OFFICIAL_TEST_URLS[0]: "1394631089c404de565df7b7aeaf9412",
    OFFICIAL_TEST_URLS[1]: "5b5b05890a5e13444e108efe57b788aa",
}
NETWORK_TIMEOUT_SECONDS = 60


def _within(path, parent):
    try:
        path.relative_to(parent)
        return True
    except ValueError:
        return False


def _safe_output_dir(out_dir, repository_root):
    repository_root = Path(repository_root).resolve()
    local_root = repository_root / ".local"
    if local_root.is_symlink():
        raise ValueError("repository .local must not be a symlink")
    local_root = local_root.resolve()
    out_dir = Path(out_dir)
    if not out_dir.is_absolute():
        out_dir = repository_root / out_dir
    out_dir = out_dir.resolve()
    if out_dir == local_root or not _within(out_dir, local_root):
        raise ValueError("QMNIST output must be a new directory inside repository .local")
    return out_dir


def _content_length(response):
    headers = getattr(response, "headers", None)
    value = headers.get("Content-Length") if headers is not None else None
    if value is None and hasattr(response, "getheader"):
        value = response.getheader("Content-Length")
    if value is None:
        return None
    try:
        length = int(value)
    except (TypeError, ValueError):
        raise ValueError("resource has an invalid Content-Length") from None
    if length <= 0:
        raise ValueError("resource has a non-positive Content-Length")
    return length


def _download_opaque(url, destination, opener, expected_md5):
    """Stream bytes to disk while computing one checksum for the whole file."""
    digest = hashlib.sha256()
    md5 = hashlib.md5(usedforsecurity=False)
    byte_count = 0
    temporary_path = None
    try:
        with opener(url) as response, tempfile.NamedTemporaryFile(
            mode="wb", dir=destination.parent, prefix=f".{destination.name}.",
            suffix=".partial", delete=False,
        ) as output:
            temporary_path = Path(output.name)
            content_length = _content_length(response)
            while True:
                chunk = response.read(1024 * 1024)
                if not chunk:
                    break
                output.write(chunk)
                digest.update(chunk)
                md5.update(chunk)
                byte_count += len(chunk)
            output.flush()
            os.fsync(output.fileno())
        if byte_count == 0:
            raise ValueError("resource is empty")
        if content_length is not None and byte_count != content_length:
            raise ValueError(
                f"resource length mismatch: received {byte_count}, expected {content_length}")
        if md5.hexdigest() != expected_md5:
            raise ValueError(f"whole-file checksum mismatch for {url}")
        os.replace(temporary_path, destination)
        temporary_path = None
    finally:
        if temporary_path is not None:
            temporary_path.unlink(missing_ok=True)
    return {
        "name": destination.name,
        "source_url": url,
        "byte_count": byte_count,
        "sha256": digest.hexdigest(),
    }


def fetch_qmnist(out_dir, repository_root=REPOSITORY_ROOT, opener=None,
                 source_urls=OFFICIAL_TEST_URLS, source_md5=OFFICIAL_TEST_MD5):
    """Download the upstream test image/extended-label pair without inspecting it."""
    if opener is None:
        opener = lambda url: urlopen(url, timeout=NETWORK_TIMEOUT_SECONDS)
    out_dir = _safe_output_dir(out_dir, repository_root)
    out_dir.parent.mkdir(parents=True, exist_ok=True)
    out_dir.mkdir(parents=False, exist_ok=False)
    try:
        files = []
        for url in source_urls:
            name = url.rsplit("/", 1)[-1]
            if not name or name in {".", ".."}:
                raise ValueError(f"resource URL has no file name: {url!r}")
            expected_md5 = source_md5.get(url)
            if not expected_md5:
                raise ValueError(f"no official whole-file checksum is declared for {url}")
            files.append(_download_opaque(url, out_dir / name, opener, expected_md5))
        manifest = {"index_range": INDEX_RANGE, "files": files}
        manifest_path = out_dir / "manifest.json"
        with manifest_path.open("x", encoding="utf-8", newline="\n") as handle:
            json.dump(manifest, handle, ensure_ascii=False, sort_keys=True, indent=2)
            handle.write("\n")
            handle.flush()
            os.fsync(handle.fileno())
    except BaseException:
        # This directory was created by this call and did not previously exist.
        for path in out_dir.iterdir():
            path.unlink()
        out_dir.rmdir()
        raise
    return manifest_path


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out-dir", default=".local/qmnist-test")
    args = parser.parse_args(argv)
    manifest_path = fetch_qmnist(args.out_dir)
    print(f"manifest={manifest_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
