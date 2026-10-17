"""Synthetic train-IDX contract checks; no MNIST dataset is read."""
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
IMAGES_LENGTH = 16 + 60000 * 784
LABELS_LENGTH = 8 + 60000
SPEC = importlib.util.spec_from_file_location('frame_mnist', TOOLS / 'frame_mnist.py')
FRAMER = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(FRAMER)


class MnistFraming(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        (ROOT / '.local').mkdir(exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix='mnist-test-', dir=ROOT / '.local')
        cls.directory = Path(cls.temporary.name)
        cls.images = cls.directory / 'train-images-idx3-ubyte'
        cls.labels = cls.directory / 'train-labels-idx1-ubyte'
        cls.pixels = [bytes((offset + i * 17) % 256 for offset in range(784))
                      for i in range(3)]
        with cls.images.open('wb') as handle:
            handle.write(struct.pack('>4I', 2051, 60000, 28, 28))
            handle.write(b''.join(cls.pixels))
            handle.truncate(IMAGES_LENGTH)
        with cls.labels.open('wb') as handle:
            handle.write(struct.pack('>2I', 2049, 60000))
            handle.write(bytes([0, 9, 4]))
            handle.truncate(LABELS_LENGTH)

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    def setUp(self):
        self.output = self.directory / self._testMethodName

    def run_tool(self, *extra):
        return subprocess.run([sys.executable, '-I', str(TOOLS / 'frame_mnist.py'),
                               '--images', str(self.images), '--labels', str(self.labels),
                               '--count', '3', '--out-dir', str(self.output), *map(str, extra)],
                              capture_output=True, text=True)

    def refuse(self, message, *extra):
        result = self.run_tool(*extra)
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn(message, result.stderr)
        self.assertFalse(self.output.exists())

    def altered(self, path, offset, replacement, message):
        with path.open('r+b') as handle:
            handle.seek(offset)
            original = handle.read(len(replacement))
            handle.seek(offset)
            handle.write(replacement)
        try:
            self.refuse(message)
        finally:
            with path.open('r+b') as handle:
                handle.seek(offset)
                handle.write(original)

    def test_first_images_and_ascii_targets_are_byte_exact(self):
        result = self.run_tool()
        self.assertEqual(result.returncode, 0, result.stderr)
        expected = b'HLSN1\n' + b''.join(
            struct.pack('>IBHH', 1, 1, 28, 28) + pixels + struct.pack('>IB', 1, label)
            for pixels, label in zip(self.pixels, b'094'))
        self.assertEqual((self.output / 'learn.hlsn').read_bytes(), expected)
        manifest = json.loads((self.output / 'mnist-manifest.json').read_text())
        self.assertEqual(manifest, {'N': 3, 'first_index': 0, 'inputs': [
            {'path': str(path), 'length': length,
             'sha256': hashlib.sha256(path.read_bytes()).hexdigest()}
            for path, length in [(self.images, IMAGES_LENGTH), (self.labels, LABELS_LENGTH)]]})
        self.assertEqual(set(path.name for path in self.output.iterdir()),
                         {'learn.hlsn', 'mnist-manifest.json'})

    def test_one_and_full_train_counts_are_accepted(self):
        for count in [1, 60000]:
            with self.subTest(count=count):
                output = self.output / str(count)
                result = self.run_tool('--count', count, '--out-dir', output)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual((output / 'learn.hlsn').stat().st_size, 6 + count * 798)

    def test_invalid_requested_counts_leave_no_output(self):
        for count in [-1, 0, 60001]:
            with self.subTest(count=count):
                self.refuse('N must be in 1..60000', '--count', count)

    def test_non_train_image_count_is_refused_by_name(self):
        for count in [0, 10000, 59999, 60001]:
            with self.subTest(count=count):
                self.altered(self.images, 4, struct.pack('>I', count), 'MNIST train only')

    def test_non_train_label_count_is_refused_by_name(self):
        self.altered(self.labels, 4, struct.pack('>I', 10000), 'MNIST train only')

    def test_wrong_image_magic_is_refused(self):
        self.altered(self.images, 0, struct.pack('>I', 2049), 'wrong IDX magic')

    def test_wrong_label_magic_is_refused(self):
        self.altered(self.labels, 0, struct.pack('>I', 2051), 'wrong IDX magic')

    def test_wrong_dimensions_are_refused(self):
        for offset in [8, 12]:
            with self.subTest(offset=offset):
                self.altered(self.images, offset, struct.pack('>I', 27),
                             'wrong MNIST dimensions')

    def test_short_and_overlong_files_are_refused(self):
        for flag, original, length in [('--images', self.images, IMAGES_LENGTH),
                                       ('--labels', self.labels, LABELS_LENGTH)]:
            for size in [0, 7, length - 1, length + 1]:
                with self.subTest(flag=flag, size=size):
                    bad = self.directory / 'bad-idx'
                    with bad.open('wb') as handle:
                        handle.write(original.read_bytes()[:16])
                        handle.truncate(size)
                    self.refuse('wrong IDX file length', flag, bad)

    def test_invalid_label_even_beyond_selected_images_is_refused(self):
        self.altered(self.labels, LABELS_LENGTH - 1, b'\x0a', 'MNIST label above 9')

    def test_compressed_input_is_not_accepted(self):
        compressed = self.directory / 'compressed-idx.gz'
        compressed.write_bytes(b'\x1f\x8b\x08\x00')
        self.refuse('wrong IDX file length', '--images', compressed)

    def test_output_outside_local_and_local_root_are_refused(self):
        outside = ROOT / ('mnist-outside-' + self.directory.name)
        for output in [outside, ROOT / '.local', ROOT / '.local' / '..' / outside.name]:
            with self.subTest(output=output):
                result = self.run_tool('--out-dir', output)
                self.assertEqual(result.returncode, 2)
                self.assertFalse(outside.exists())

    def test_existing_directory_or_file_is_unchanged(self):
        self.output.mkdir()
        marker = self.output / 'keep'
        marker.write_bytes(b'unchanged')
        result = self.run_tool()
        self.assertEqual(result.returncode, 2)
        self.assertIn('already exists', result.stderr)
        self.assertEqual(marker.read_bytes(), b'unchanged')
        existing_file = self.directory / 'existing-file'
        existing_file.write_bytes(b'keep')
        result = self.run_tool('--out-dir', existing_file)
        self.assertEqual(result.returncode, 2)
        self.assertEqual(existing_file.read_bytes(), b'keep')

    def test_symlink_escape_and_existing_dangling_symlink_are_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            escape = self.directory / 'escape'
            escape.symlink_to(directory, target_is_directory=True)
            result = self.run_tool('--out-dir', escape / 'out')
            self.assertEqual(result.returncode, 2)
            self.assertFalse((Path(directory) / 'out').exists())
        target = self.directory / 'absent'
        self.output.symlink_to(target, target_is_directory=True)
        result = self.run_tool()
        self.assertEqual(result.returncode, 2)
        self.assertIn('already exists', result.stderr)
        self.assertTrue(self.output.is_symlink())
        self.assertFalse(target.exists())

    def test_missing_input_leaves_no_output(self):
        self.refuse('No such file', '--labels', self.directory / 'absent-labels')

    def test_write_failure_removes_created_output(self):
        with patch.object(Path, 'write_text', side_effect=OSError('synthetic write failure')):
            with self.assertRaisesRegex(OSError, 'synthetic write failure'):
                FRAMER.frame(self.images, self.labels, 3, self.output)
        self.assertFalse(self.output.exists())


if __name__ == '__main__':
    unittest.main()
