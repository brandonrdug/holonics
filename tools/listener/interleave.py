"""Byte-exact round-robin HLSN1 section framing and exterior provenance."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import struct
import sys

ROOT = Path(__file__).resolve().parents[2]


def sections(data):
    if not data.startswith(b'HLSN1\n'):
        raise ValueError('non-HLSN1 input')
    at = 6
    def take(n):
        nonlocal at
        end = at + n
        if end > len(data):
            raise ValueError('truncated HLSN1 input')
        value = data[at:end]
        at = end
        return value
    def u32():
        return struct.unpack('>I', take(4))[0]
    result = []
    while at < len(data):
        first = at
        kinds = []
        cells = 0
        for _ in range(u32()):
            kind = take(1)[0]
            kinds.append(kind)
            if kind == 0:
                n = u32()
            elif kind == 1:
                width, height = struct.unpack('>HH', take(4))
                n = width * height
            elif kind == 2:
                raise ValueError('PCM passage is not joined to the listener')
            else:
                raise ValueError(f'unknown HLSN1 passage kind {kind}')
            take(n)
            cells += 2 * (n + 1)
        target = u32()
        take(target)
        target_cells = 2 * (target + 1) if target else 0
        result.append((data[first:at], kinds, cells, target_cells))
    return result


def interleave(rounds, sources, out_dir):
    requested = Path(out_dir)
    if requested.exists() or requested.is_symlink():
        raise ValueError('output directory already exists')
    out = requested.resolve()
    local = ROOT / '.local'
    if out == local or local not in out.parents:
        raise ValueError('output directory must be below repository .local/')
    if out.exists():
        raise ValueError('output directory already exists')
    if rounds <= 0:
        raise ValueError('rounds must be positive')
    seen = set()
    inputs, framed = [], []
    for source in sources:
        label, sep, path = source.partition('=')
        if not sep or not label or not path:
            raise ValueError('source must be LABEL=PATH')
        if label in seen:
            raise ValueError('duplicate source label')
        seen.add(label)
        data = Path(path).read_bytes()
        parsed = sections(data)
        if len(parsed) < rounds:
            raise ValueError(f'source {label} has fewer than {rounds} sections')
        inputs.append({'label': label, 'path': path, 'length': len(data), 'sha256': hashlib.sha256(data).hexdigest()})
        framed.append((label, path, parsed))
    if not framed:
        raise ValueError('at least one source is required')
    manifest = {'rounds': rounds, 'inputs': inputs, 'sections': []}
    out.mkdir(parents=True, exist_ok=False)
    try:
        with (out / 'learn.hlsn').open('xb') as handle:
            handle.write(b'HLSN1\n')
            for r in range(rounds):
                for label, path, source in framed:
                    raw, kinds, source_cells, target_cells = source[r]
                    handle.write(raw)
                    manifest['sections'].append({'index': len(manifest['sections']), 'source_label': label,
                        'source_path': path, 'source_section_index': r, 'passage_kinds': kinds,
                        'source_cells': source_cells, 'target_cells': target_cells,
                        'total_cells': source_cells + target_cells})
        (out / 'learn-manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
    except BaseException:
        shutil.rmtree(out)
        raise
    return manifest


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rounds', type=int, required=True)
    parser.add_argument('--source', action='append', required=True)
    parser.add_argument('--out-dir', required=True)
    args = parser.parse_args(argv)
    manifest = interleave(args.rounds, args.source, args.out_dir)
    print(f"rounds={args.rounds} sections={len(manifest['sections'])}")
    return 0


if __name__ == '__main__':
    try:
        raise SystemExit(main())
    except (OSError, ValueError) as error:
        print(f'interleave: {error}', file=sys.stderr)
        raise SystemExit(2)
