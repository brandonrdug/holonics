"""Synthetic exterior-contract tests; no QMNIST files or network are used."""

from hashlib import md5, sha256
from io import BytesIO
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest


TOOL = Path(__file__).with_name("fetch_qmnist.py")
spec = importlib.util.spec_from_file_location("fetch_qmnist", TOOL)
fetch_qmnist = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fetch_qmnist)


class SyntheticResponse(BytesIO):
    def __init__(self, payload, content_length=None):
        super().__init__(payload)
        self.headers = {}
        if content_length is not None:
            self.headers["Content-Length"] = str(content_length)


class OpaqueFetch(unittest.TestCase):
    def test_downloads_only_file_level_metadata_inside_local(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / ".local").mkdir()
            payloads = [b"synthetic compressed image bytes", b"synthetic extended-label bytes"]
            requested = []

            def opener(url):
                index = len(requested)
                requested.append(url)
                return SyntheticResponse(payloads[index], len(payloads[index]))

            source_md5 = {url: md5(payload, usedforsecurity=False).hexdigest()
                          for url, payload in zip(fetch_qmnist.OFFICIAL_TEST_URLS, payloads)}

            manifest_path = fetch_qmnist.fetch_qmnist(
                root / ".local" / "qmnist-test", root, opener=opener,
                source_md5=source_md5)
            manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
            self.assertEqual(requested, list(fetch_qmnist.OFFICIAL_TEST_URLS))
            self.assertEqual(manifest["index_range"], {
                "start_inclusive": 10_000, "end_inclusive": 59_999})
            self.assertEqual(set(manifest), {"index_range", "files"})
            self.assertEqual(len(manifest["files"]), 2)
            self.assertEqual(manifest_path.parent.parent, root / ".local")
            for entry, url, payload in zip(manifest["files"], requested, payloads):
                self.assertEqual(set(entry), {"name", "source_url", "byte_count", "sha256"})
                self.assertEqual(entry["name"], url.rsplit("/", 1)[-1])
                self.assertEqual(entry["source_url"], url)
                self.assertEqual(entry["byte_count"], len(payload))
                self.assertEqual(entry["sha256"], sha256(payload).hexdigest())
                self.assertEqual((manifest_path.parent / entry["name"]).read_bytes(), payload)
            serialized = manifest_path.read_text(encoding="utf-8").lower()
            self.assertNotIn("pixel", serialized)
            self.assertNotIn("per_digit", serialized)

            request_count = 0

            def fail_on_second_resource(url):
                nonlocal request_count
                request_count += 1
                if request_count == 2:
                    raise OSError("synthetic second-resource failure")
                payload = b"synthetic first-resource bytes"
                return SyntheticResponse(payload, len(payload))

            with self.assertRaises(OSError):
                fetch_qmnist.fetch_qmnist(root / ".local" / "partial", root,
                                          opener=fail_on_second_resource,
                                          source_md5={fetch_qmnist.OFFICIAL_TEST_URLS[0]:
                                              md5(b"synthetic first-resource bytes",
                                                  usedforsecurity=False).hexdigest(),
                                              fetch_qmnist.OFFICIAL_TEST_URLS[1]:
                                              source_md5[fetch_qmnist.OFFICIAL_TEST_URLS[1]]})
            self.assertFalse((root / ".local" / "partial").exists())
            self.assertEqual(list((root / ".local").glob(".partial.*.partial")), [])

            short_payload = b"truncated but otherwise valid synthetic file"
            short_md5 = md5(short_payload, usedforsecurity=False).hexdigest()
            with self.assertRaisesRegex(ValueError, "length mismatch"):
                fetch_qmnist.fetch_qmnist(
                    root / ".local" / "short", root,
                    opener=lambda url: SyntheticResponse(short_payload, len(short_payload) + 1),
                    source_md5={fetch_qmnist.OFFICIAL_TEST_URLS[0]: short_md5,
                                fetch_qmnist.OFFICIAL_TEST_URLS[1]: source_md5[
                                    fetch_qmnist.OFFICIAL_TEST_URLS[1]]})
            self.assertFalse((root / ".local" / "short").exists())

            with self.assertRaisesRegex(ValueError, "whole-file checksum mismatch"):
                fetch_qmnist.fetch_qmnist(
                    root / ".local" / "wrong-digest", root,
                    opener=lambda url: SyntheticResponse(short_payload, len(short_payload)),
                    source_md5={fetch_qmnist.OFFICIAL_TEST_URLS[0]: "0" * 32,
                                fetch_qmnist.OFFICIAL_TEST_URLS[1]: source_md5[
                                    fetch_qmnist.OFFICIAL_TEST_URLS[1]]})
            self.assertFalse((root / ".local" / "wrong-digest").exists())

    def test_refuses_output_outside_local_before_opening_source(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / ".local").mkdir()
            opened = []
            with self.assertRaises(ValueError):
                fetch_qmnist.fetch_qmnist(root / "public", root,
                                          opener=lambda url: opened.append(url))
            self.assertEqual(opened, [])
            self.assertFalse((root / "public").exists())

            local = root / ".local"
            local.rmdir()
            outside = root / "outside-target"
            outside.mkdir()
            local.symlink_to(outside, target_is_directory=True)
            with self.assertRaises(ValueError):
                fetch_qmnist.fetch_qmnist(local / "qmnist-test", root,
                                          opener=lambda url: opened.append(url))
            self.assertEqual(list(outside.iterdir()), [])

    def test_refuses_existing_output_directory(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            target = root / ".local" / "qmnist-test"
            target.mkdir(parents=True)
            opened = []
            with self.assertRaises(FileExistsError):
                fetch_qmnist.fetch_qmnist(target, root,
                                          opener=lambda url: opened.append(url))
            self.assertEqual(opened, [])


if __name__ == "__main__":
    unittest.main()
