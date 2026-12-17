#!/usr/bin/env python3
"""Lay recordings and images as equal-sized paths. Each receptor sees its own example only.

python3 tools/gesture_panel.py RECORDINGS [MNIST] > build/paths
python3 tools/gesture_panel.py earlier WORLD_DIR > build/earlier
python3 tools/gesture_panel.py table < build/paths
RECORDINGS is the Free Spoken Digit Dataset recordings/ directory (8 kHz mono).
MNIST holds the four original compressed IDX files. The two senses use the same digit names.
The header gives the number of moments and channels. Each line holds a sense, fold, label and
the nonnegative readings in time order. Fold zero denotes the permanent teaching set.
"""
import gzip
import math
from pathlib import Path
import struct
import sys
import wave

import numpy as np

WINDOW, TIMES, BANDS = 256, 16, 28
UNIT = 1 << 20


def roots(n):
    """Roots of unity by bisection of the upper semicircle, in Q20."""
    x, y, size = -UNIT, 0, 2
    while size < n:
        x, y = math.isqrt((UNIT + x) * UNIT // 2), math.isqrt((UNIT - x) * UNIT // 2)
        size *= 2
    c, s = UNIT, 0
    out = []
    for _ in range(n // 2):
        out.append((c, s))
        c, s = (x*c - y*s + UNIT//2)//UNIT, (x*s + y*c + UNIT//2)//UNIT
    return np.array(out, dtype=np.int64).T


COS, SIN = roots(WINDOW)
HANN = UNIT - np.concatenate([COS, -COS])
ORDER = [int(f"{i:08b}"[::-1], 2) for i in range(WINDOW)]
# Roughly logarithmic above 500 Hz. Each bin 1..127 enters one band, DC and Nyquist excluded.
EDGES = np.cumsum([0] + [2]*8 + [3]*3 + [4]*3 + [5]*3 + [6]*3 + [7]*3 + [8]*3 + [9])


def spectrum(x):
    """Windowed radix-two Fourier power. The rank of the batch never enters a transform."""
    r = ((x * HANN + UNIT) // (2*UNIT))[:, ORDER].copy()
    j = np.zeros_like(r)
    h = 1
    while h < WINDOW:
        v, w = r.reshape(-1, 2*h), j.reshape(-1, 2*h)
        c, s = COS[::WINDOW//(2*h)], SIN[::WINDOW//(2*h)]
        u = (v[:, h:]*c - w[:, h:]*s + UNIT//2)//UNIT
        z = (v[:, h:]*s + w[:, h:]*c + UNIT//2)//UNIT
        v[:, h:] = v[:, :h] - u
        w[:, h:] = w[:, :h] - z
        v[:, :h] += u
        w[:, :h] += z
        h *= 2
    p = r[:, 1:WINDOW//2]**2 + j[:, 1:WINDOW//2]**2
    return np.add.reduceat(p, EDGES, axis=1)


def stretch(x, rows):
    """Overlap of two partitions of the same interval in whole numbers."""
    n = len(x)
    w = np.minimum(np.arange(rows+1)[:, None]*n, np.arange(n+1)[None, :]*rows)
    return np.diff(np.diff(w, axis=0), axis=1) @ x // n


def sound(p):
    """Keep the span within 1/100 of peak energy, read 12 binary places below peak in quarter bits."""
    e = p.sum(axis=1)
    peak = int(e.max())
    if peak == 0:
        return np.zeros((TIMES, BANDS), dtype=np.int64)
    on = np.flatnonzero(e >= (peak + 99)//100)
    # Compare to the fourth roots of powers of two. Use Python integers for the fourth power.
    thresholds = [math.isqrt(math.isqrt((peak**4 << k) >> 48)) for k in range(48)]
    return stretch(np.searchsorted(thresholds, p[on[0]:on[-1]+1]), TIMES)


def recordings(root):
    files = []
    for path in root.glob('*.wav'):
        digit, speaker, take = path.stem.split('_')
        files.append((int(take), speaker, int(digit), path))
    speakers = sorted({sp for _, sp, _, _ in files})
    if len(speakers) < 2:
        raise ValueError("expected recordings from at least two speakers")
    print("folds", *speakers, file=sys.stderr)
    for take, sp, digit, path in sorted(files):
        with wave.open(str(path)) as f:
            if f.getparams()[:3] != (1, 2, 8000):
                raise ValueError(f"expected mono 8 kHz 16-bit PCM in {path}")
            data = np.frombuffer(f.readframes(f.getnframes()), '<i2').astype(np.int64)
        x = np.lib.stride_tricks.sliding_window_view(np.pad(data, WINDOW//2), WINDOW)[::WINDOW//4]
        yield 0, speakers.index(sp)+1, digit, sound(spectrum(x))


def images(root, train=2500, test=500):
    for prefix, fold, count in (('train', 0, train), ('t10k', 1, test)):
        with gzip.open(root / (prefix + '-images-idx3-ubyte.gz')) as xs, gzip.open(root / (prefix + '-labels-idx1-ubyte.gz')) as ys:
            m, n, h, w = struct.unpack('>4I', xs.read(16))
            if (m, h, w) != (2051, 28, BANDS) or struct.unpack('>2I', ys.read(8)) != (2049, n) or n < count:
                raise ValueError("bad MNIST header")
            for _ in range(count):
                pixels = np.frombuffer(xs.read(h*w), 'u1').reshape(h, w)
                yield 1, fold, ys.read(1)[0], stretch(pixels, TIMES)



def log_bits(n):
    """Sixteen places of log2 by squaring, as in hold_lg for small counts."""
    k = n.bit_length()-1
    y, out = n << (31-k), k << 16
    for bit in range(15, -1, -1):
        y = y*y >> 31
        if y >= 1 << 32:
            y >>= 1
            out |= 1 << bit
    return out


def table(inputs, labels, train, bins, ranks):
    """Per-cell Laplace counts, read before seeing the held-out speaker."""
    cuts = (np.sort(inputs[train], axis=0)[np.arange(1, bins)*sum(train)//bins] if ranks else None)
    if ranks:
        x = sum((inputs >= cut).astype(np.int64) for cut in cuts)
    else:
        x = inputs
    kinds = int(labels[train].max())+1
    counts = np.ones((kinds, x.shape[1], bins), dtype=np.int64)
    at = np.arange(x.shape[1])
    for row, label in zip(x[train], labels[train]):
        counts[label, at, row] += 1
    lg = np.array([0] + [log_bits(i) for i in range(1, int(sum(train))+bins+1)])
    cell = lg[counts] - lg[counts.sum(axis=2, keepdims=True)]
    return sum(int(cell[:, at, row].sum(axis=1).argmax() == label) for row, label in zip(x[~train], labels[~train]))


def compare(source):
    t, d = map(int, source.readline().split())
    data = np.loadtxt(source, dtype=np.int64, ndmin=2)
    if data.shape[1] != 3+t*d:
        raise ValueError("wrong path length")
    for mode in np.unique(data[:, 0]):
        rows = data[data[:, 0] == mode]
        fold, labels, x = rows[:, 1], rows[:, 2], rows[:, 3:]
        for ranks in (False, True):
            counts = []
            for f in sorted(set(fold)-{0}):
                train = fold != f
                bins = 8 if ranks else int(x[train].max())+2
                # A new level shares the one extra bin. The denominator includes it in all cells.
                counts.append(table(np.minimum(x, bins-1) if not ranks else x, labels, train, bins, ranks))
            print("sound" if mode == 0 else "sight", "ranked" if ranks else "levels", *counts, "total", sum(counts))


def earlier(directory):
    """Pre-cut anonymous 8 x 33 paths from a set of held-out sound panels."""
    print(8, 33)
    streams = []
    for key in ("all_george", "all_jackson", "all_lucas", "a1", "all_theo", "all_yweweler"):
        rows = (directory / (key + "-shown.txt")).read_bytes().splitlines()
        if len(rows) != 500 or not all(len(r) == 266 and r[0] == r[-1] and max(r[1:-1]) < 8 for r in rows):
            raise ValueError("expected two matching labels around each 264-cell path")
        streams.append(rows)
    for group in zip(*streams, strict=True):
        for fold, r in enumerate(group, 1):
            print(0, fold, r[0]-48, *r[1:-1])


def panel(args):
    if args == ["table"]:
        return compare(sys.stdin)
    if len(args) == 2 and args[0] == "earlier":
        return earlier(Path(args[1]))
    if len(args) not in (1, 2):
        raise SystemExit(__doc__)
    from itertools import zip_longest
    print(TIMES, BANDS)
    for group in zip_longest(recordings(Path(args[0])), images(Path(args[1])) if len(args) > 1 else ()):
        for row in group:
            if row:
                mode, fold, digit, readings = row
                print(mode, fold, digit, *map(int, readings.flat))


if __name__ == '__main__':
    panel(sys.argv[1:])
