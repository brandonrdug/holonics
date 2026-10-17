"""Exterior HLSN1 framing of the uncompressed, complete MNIST train IDX inputs."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import struct
import sys

ROOT = Path(__file__).resolve().parents[2]


def output_dir(value):
    requested = Path(value)
    if requested.exists() or requested.is_symlink():
        raise ValueError('output directory already exists')
    path = requested.resolve()
    local = ROOT / '.local'
    if path == local or local not in path.parents:
        raise ValueError('output directory must be below repository .local/')
    if path.exists():
        raise ValueError('output directory already exists')
    return path


def frame(images_path, labels_path, count, out_dir):
    out = output_dir(out_dir)
    if not 1 <= count <= 60000:
        raise ValueError('N must be in 1..60000')
    images_path, labels_path = Path(images_path), Path(labels_path)
    images, labels = images_path.read_bytes(), labels_path.read_bytes()
    if len(images) < 16 or len(labels) < 8:
        raise ValueError('wrong IDX file length')
    magic, total, rows, columns = struct.unpack('>4I', images[:16])
    label_magic, label_total = struct.unpack('>2I', labels[:8])
    if total != 60000 or label_total != 60000:
        raise ValueError('MNIST train only')
    if magic != 2051 or label_magic != 2049:
        raise ValueError('wrong IDX magic')
    if rows != 28 or columns != 28:
        raise ValueError('wrong MNIST dimensions')
    if len(images) != 16 + 60000 * 784 or len(labels) != 8 + 60000:
        raise ValueError('wrong IDX file length')
    if any(label > 9 for label in labels[8:]):
        raise ValueError('MNIST label above 9')
    manifest = {'N': count, 'first_index': 0, 'inputs': [
        {'path': str(path), 'length': len(data), 'sha256': hashlib.sha256(data).hexdigest()}
        for path, data in [(images_path, images), (labels_path, labels)]]}
    out.mkdir(parents=True, exist_ok=False)
    try:
        with (out / 'learn.hlsn').open('xb') as handle:
            handle.write(b'HLSN1\n')
            for index in range(count):
                handle.write(struct.pack('>IBHH', 1, 1, 28, 28))
                handle.write(images[16 + index * 784:16 + (index + 1) * 784])
                handle.write(struct.pack('>IB', 1, 0x30 + labels[8 + index]))
        (out / 'mnist-manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
    except BaseException:
        shutil.rmtree(out)
        raise
    return manifest


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--images', required=True)
    parser.add_argument('--labels', required=True)
    parser.add_argument('--count', type=int, required=True)
    parser.add_argument('--out-dir', required=True)
    args = parser.parse_args(argv)
    frame(args.images, args.labels, args.count, args.out_dir)
    print(f'sections={args.count} first_index=0')
    return 0


if __name__ == '__main__':
    try:
        raise SystemExit(main())
    except (OSError, ValueError) as error:
        print(f'frame_mnist: {error}', file=sys.stderr)
        raise SystemExit(2)
