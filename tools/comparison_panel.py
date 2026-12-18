"""One held speaker at a time, both sides of release, no answers on queries.

    python3 tools/comparison_panel.py build/transport PATHS [levels] [card]
    python3 tools/comparison_panel.py folds EAR JOINT DIR

The source has a shape line, then sense, speaker, digit and the turn's
coordinates as in gesture_panel.py or waves ear. The "levels" flag uses
the same eight-level chart as sound_raster.py. Only sense zero enters.
"""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import sys

from sound_raster import LEVELS, SCALE, dealt, rasters


def read(path, levels):
    with open(path, 'rb') as f:
        shape = f.readline().strip()
        t, d = map(int, shape.split())
        rows = []
        for line in f:
            if not line.strip():
                continue
            sense, speaker, label, cells = line.split(None, 3)
            if int(sense):
                continue
            values = [int(x) for x in cells.split()]
            if len(values) != t * d or min(values) < 0:
                raise ValueError("malformed turn")
            if levels:
                values = [min(LEVELS - 1, x * LEVELS // SCALE) for x in values]
            rows.append((int(speaker), int(label), ' '.join(map(str, values)).encode()))
    return shape, rows


def survey(binary, shape, train, test, card=False):
    # The alphabet also grows after the prediction. A test-only label
    # must remain unavailable even on its second visit.
    examples = [str(y + 1).encode() + b' ' + x for _, y, x in train]
    queries = [b'0 ' + x for _, _, x in test]
    batch = [shape, *examples, *queries, str(2 * sys.maxsize + 1).encode(), *queries]
    p = subprocess.run(
        [binary, 'compare', *(['card'] if card else [])],
        input=b'\n'.join(batch) + b'\n',
        check=True,
        capture_output=True,
    )
    lines = p.stdout.splitlines()
    if len(lines) != len(train) + 2 * len(test):
        raise ValueError("wrong number of responses")
    lines = lines[len(train) :]
    assert lines[: len(test)] == lines[len(test) :]
    out = [tuple(map(int, line.split())) for line in lines[: len(test)]]
    names = {a for _, a, _ in train}
    assert all(y in names for y, *_ in out)
    return out


def measure(binary, shape, rows, card=False):
    speakers = sorted({s for s, _, _ in rows})
    if len(speakers) < 2:
        raise ValueError("need more than one fold")

    def run(task):
        order, f = task
        train = [v for v in rows if v[0] != f]
        test = [v for v in rows if v[0] == f]
        if order == 'dealt':
            train = dealt(train)
        elif order == 'backward':
            train.reverse()
        elif order == 'by-label':
            width = len({(s, y) for s, y, _ in train})
            train = [
                x for i in range(0, len(train), width) for x in sorted(train[i : i + width], key=lambda v: (v[1], v[0]))
            ]
        answers = survey(binary, shape, train, test, card)
        vote, potential = [sum(a[i] == y for a, (_, y, _) in zip(answers, test, strict=True)) for i in (0, 2)]
        return vote, potential, sum(a[-1] > 0 for a in answers), len(test)

    with ThreadPoolExecutor(max_workers=1 if card else 3) as workers:
        for order in ('forward', 'dealt', 'by-label', 'backward'):
            scores = list(workers.map(run, [(order, f) for f in speakers]))
            v, p, contested, n = map(sum, zip(*scores))
            folds = ' '.join(f'{f}={a[0]}/{a[3]}' for f, a in zip(speakers, scores))
            print(f'{order} votes={v}/{n} potential={p} winner_lost_an_edge={contested} {folds}', flush=True)


def folds(ear, world, folder):
    """Re-lay the existing speech slots, leaving the rest of a joint world byte-exact."""
    sounds = list(rasters(ear))
    widths = {n for _, _, n in sounds}
    if len(widths) != 1:
        raise ValueError("one common turn size required")
    data = Path(world).read_bytes()
    slots = list(re.finditer(rb'(?m)^([A-J])[\x00-\x07]{%d}\1\n' % widths.pop(), data))
    if not slots:
        raise ValueError("no complete sound turns in the source")
    speakers = sorted({s for s, _, _ in sounds})
    pairs = []
    for held in speakers:
        teach = dealt([x for s, x, _ in sounds if s != held])
        ask = [x for s, x, _ in sounds if s == held]
        if len(teach) != len(slots):
            raise ValueError("the existing sound slots do not fit this fold")
        pairs.append((held, teach, ask))
    folder = Path(folder)
    folder.mkdir(parents=True, exist_ok=False)
    for held, teach, ask in pairs:
        joint = bytearray(data)
        for m, x in zip(slots, teach, strict=True):
            if len(x) != m.end() - m.start():
                raise ValueError("different length turns")
            joint[m.start() : m.end()] = x
        (folder / f'{held}-train').write_bytes(b''.join(teach))
        (folder / f'{held}-held').write_bytes(b''.join(ask))
        (folder / f'{held}-joint').write_bytes(joint)
        print(f'fold={held} train={len(teach)} held={len(ask)} unchanged={data == joint}')


if __name__ == '__main__':
    if len(sys.argv) == 5 and sys.argv[1] == 'folds':
        folds(*sys.argv[2:])
        sys.exit(0)
    if len(sys.argv) < 3 or set(sys.argv[3:]) - {'levels', 'card'}:
        sys.exit(__doc__)
    measure(Path(sys.argv[1]).resolve(), *read(sys.argv[2], 'levels' in sys.argv[3:]), 'card' in sys.argv[3:])
