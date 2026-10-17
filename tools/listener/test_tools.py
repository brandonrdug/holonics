"""Byte-exact HLSN1 interleaving and exterior-cell manifest contracts."""
import hashlib
import importlib.util
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch


TOOLS = Path(__file__).resolve().parent
ROOT = TOOLS.parents[1]
SPEC = importlib.util.spec_from_file_location('interleave', TOOLS / 'interleave.py')
FRAMER = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(FRAMER)


def octets(data):
    return b'\x00' + struct.pack('>I', len(data)) + data


def raster(width, height, data):
    assert width * height == len(data)
    return b'\x01' + struct.pack('>HH', width, height) + data


def section(passages, target):
    return struct.pack('>I', len(passages)) + b''.join(passages) + \
        struct.pack('>I', len(target)) + target


class ListenerInterleaving(unittest.TestCase):
    def setUp(self):
        (ROOT / '.local').mkdir(exist_ok=True)
        self.temporary = tempfile.TemporaryDirectory(prefix='interleave-test-', dir=ROOT / '.local')
        self.addCleanup(self.temporary.cleanup)
        self.directory = Path(self.temporary.name)
        self.output = self.directory / 'out'
        self.raw = [
            [section([octets(b'G\x00\r\n')], b'answer\n'), section([octets(b'')], b'')],
            [section([raster(2, 1, b'\x00\xff')], b'7'),
             section([raster(1, 3, b'\xff\x80\x01')], b'0')],
            [section([octets(b'HLSN1\n'), raster(1, 1, b'\x80')], b'\x00\xff'),
             section([], b'target')]]
        # Deliberately nonalphabetical labels establish flag order, not sorted order.
        self.labels = ['z-gsm8k', 'a-mnist', 'm-corpus']
        self.paths = []
        for index, raw in enumerate(self.raw):
            path = self.directory / ('input-' + str(index) + '.hlsn')
            path.write_bytes(b'HLSN1\n' + b''.join(raw))
            self.paths.append(path)
        self.sources = [label + '=' + str(path) for label, path in zip(self.labels, self.paths)]

    def run_tool(self, sources=None, rounds=2, output=None):
        command = [sys.executable, '-I', str(TOOLS / 'interleave.py'),
                   '--rounds', str(rounds), '--out-dir', str(output or self.output)]
        for source in self.sources if sources is None else sources:
            command.extend(['--source', source])
        return subprocess.run(command, capture_output=True, text=True)

    def refuse(self, message, sources=None, rounds=2):
        result = self.run_tool(sources=sources, rounds=rounds)
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn(message, result.stderr)
        self.assertFalse(self.output.exists())

    def test_round_robin_copies_exact_section_bytes_and_manifest(self):
        result = self.run_tool()
        self.assertEqual(result.returncode, 0, result.stderr)
        expected = b'HLSN1\n' + b''.join(self.raw[source][round_index]
                                             for round_index in range(2) for source in range(3))
        self.assertEqual((self.output / 'learn.hlsn').read_bytes(), expected)
        source_cells = [10, 6, 18, 2, 8, 0]
        target_cells = [16, 4, 6, 0, 4, 14]
        kinds = [[0], [1], [0, 1], [0], [1], []]
        expected_manifest = {'rounds': 2, 'inputs': [
            {'label': label, 'path': str(path), 'length': path.stat().st_size,
             'sha256': hashlib.sha256(path.read_bytes()).hexdigest()}
            for label, path in zip(self.labels, self.paths)], 'sections': [
                {'index': i, 'source_label': self.labels[i % 3],
                 'source_path': str(self.paths[i % 3]), 'source_section_index': i // 3,
                 'passage_kinds': kinds[i], 'source_cells': source_cells[i],
                 'target_cells': target_cells[i], 'total_cells': source_cells[i] + target_cells[i]}
                for i in range(6)]}
        self.assertEqual(json.loads((self.output / 'learn-manifest.json').read_text()),
                         expected_manifest)
        self.assertEqual(set(path.name for path in self.output.iterdir()),
                         {'learn.hlsn', 'learn-manifest.json'})

    def test_extra_source_sections_are_not_emitted(self):
        result = self.run_tool(rounds=1)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual((self.output / 'learn.hlsn').read_bytes(),
                         b'HLSN1\n' + b''.join(raw[0] for raw in self.raw))

    def test_short_source_is_refused(self):
        self.refuse('fewer than 3 sections', rounds=3)

    def test_empty_source_is_short(self):
        self.paths[1].write_bytes(b'HLSN1\n')
        self.refuse('fewer than 2 sections')

    def test_wrong_or_incomplete_magic_is_refused(self):
        for data in [b'', b'HLSN1', b'HLSN2\n' + self.raw[0][0]]:
            with self.subTest(data=data):
                self.paths[0].write_bytes(data)
                self.refuse('non-HLSN1 input')

    def test_pcm_is_refused_even_after_requested_slice(self):
        pcm = section([b'\x02' + struct.pack('>IIh', 16000, 1, -3)], b'')
        self.paths[0].write_bytes(b'HLSN1\n' + self.raw[0][0] + pcm)
        self.refuse('PCM passage', rounds=1)

    def test_duplicate_labels_are_refused(self):
        self.refuse('duplicate source label', [self.sources[0], self.sources[0]])

    def test_truncated_section_fields_and_payloads_are_refused(self):
        raw = section([octets(b'abc'), raster(2, 1, b'xy')], b'target')
        for end in range(1, len(raw)):
            with self.subTest(end=end):
                self.paths[0].write_bytes(b'HLSN1\n' + raw[:end])
                self.refuse('truncated HLSN1 input', rounds=1)

    def test_unknown_passage_kind_is_refused(self):
        self.paths[0].write_bytes(b'HLSN1\n' + section([b'\x03'], b''))
        self.refuse('unknown HLSN1 passage kind 3', rounds=1)

    def test_invalid_rounds_and_source_arguments_are_refused(self):
        for count in [-1, 0]:
            with self.subTest(rounds=count):
                self.refuse('rounds must be positive', rounds=count)
        for source in ['label', '=path', 'label=']:
            with self.subTest(source=source):
                self.refuse('source must be LABEL=PATH', [source])
        with self.assertRaisesRegex(ValueError, 'at least one source'):
            FRAMER.interleave(1, [], self.output)
        self.assertFalse(self.output.exists())

    def test_missing_source_leaves_no_output(self):
        self.refuse('No such file', ['missing=' + str(self.directory / 'absent')])

    def test_outside_local_or_local_root_is_refused(self):
        outside = ROOT / ('interleave-outside-' + self.directory.name)
        for output in [outside, ROOT / '.local', ROOT / '.local' / '..' / outside.name]:
            with self.subTest(output=output):
                result = self.run_tool(output=output)
                self.assertEqual(result.returncode, 2)
                self.assertFalse(outside.exists())

    def test_existing_directory_or_file_is_preserved(self):
        self.output.mkdir()
        marker = self.output / 'keep'
        marker.write_bytes(b'unchanged')
        result = self.run_tool()
        self.assertEqual(result.returncode, 2)
        self.assertIn('already exists', result.stderr)
        self.assertEqual(marker.read_bytes(), b'unchanged')
        path = self.directory / 'existing-file'
        path.write_bytes(b'keep')
        result = self.run_tool(output=path)
        self.assertEqual(result.returncode, 2)
        self.assertEqual(path.read_bytes(), b'keep')

    def test_symlink_escape_and_dangling_existing_symlink_are_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            escape = self.directory / 'escape'
            escape.symlink_to(directory, target_is_directory=True)
            result = self.run_tool(output=escape / 'out')
            self.assertEqual(result.returncode, 2)
            self.assertFalse((Path(directory) / 'out').exists())
        target = self.directory / 'absent'
        self.output.symlink_to(target, target_is_directory=True)
        result = self.run_tool()
        self.assertEqual(result.returncode, 2)
        self.assertIn('already exists', result.stderr)
        self.assertTrue(self.output.is_symlink())
        self.assertFalse(target.exists())

    def test_write_failure_removes_created_output(self):
        with patch.object(Path, 'write_text', side_effect=OSError('synthetic write failure')):
            with self.assertRaisesRegex(OSError, 'synthetic write failure'):
                FRAMER.interleave(2, self.sources, self.output)
        self.assertFalse(self.output.exists())


if __name__ == '__main__':
    unittest.main()
