"""Calibrate a change of sensors on a different family of unlabelled observations.

    python3 tools/relation_panel.py build/transport joint.paths [ink|clock]

The native comparison graphs learn on their own labelled teaching examples.
The chart relation only sees two simultaneous presentations of *other* examples.
The default calibrates on the MNIST training images and tests on speech.
"ink" reverses the roles. "clock" tests variable delays and single deletions. Time boundaries and the pairing are supplied.
"""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys

from alternation_panel import read
from comparison_panel import survey


def sensor(x, name):
    # Public linear readouts, never supplied to the relation.
    if name == 'pairs':
        return [a + b for a, b in zip(x[::2], x[1::2], strict=True)]
    weight = 2 if name in ('weighted', 'mirrored') else 1
    y = [a * weight + b for a, b in zip(x, x[1:] + x[:1], strict=True)]
    return y[::-1] if name == 'mirrored' else y


def cells(x):
    return ' '.join(map(str, x))


def readout(binary, name, calibration, frames, shifted=False):
    """All labels removed. First learn, then read both sides on separate commands."""
    m, d = len(sensor(calibration[0], name)), len(calibration[0])
    rows = [f'{m} {d}']
    for i, x in enumerate(calibration):
        y = sensor(calibration[(i + int(shifted)) % len(calibration)], name)
        rows.append('hear ' + cells(y) + ' ' + cells(x))
        rows.append('rank')
    rows.extend(('seal', 'rank', 'normal'))
    if not shifted:
        for x in frames:
            rows.append('read ' + cells(sensor(x, name)))
        for x in frames:
            rows.append('project ' + cells(x))
    p = subprocess.run([binary, 'relation'], input='\n'.join(rows) + '\n', text=True, check=True, capture_output=True)
    out = p.stdout.splitlines()
    k = len(calibration)
    ranks = [tuple(map(int, line.split())) for line in out[: k + 1]]
    last = [i + 1 for i, (a, b) in enumerate(zip(ranks, [(0, 0, 1), *ranks[:-1]])) if a[:2] != b[:2]]
    print(
        f'{name} shifted={shifted} rank={ranks[-1][0]} lost={ranks[-1][1]} '
        f'last_growth={last[-1] if last else 0}/{k} scale_bits={ranks[-2][2]}->{ranks[-1][2]}',
        flush=True,
    )
    if shifted:
        return ranks[-1], [], [], None

    def unpack(line):
        p, *v = map(int, line.split())
        if not p:
            raise ValueError('outside the calibrated span')
        if len(v) != d or any(a % p for a in v):
            raise ValueError('expected a whole release for these readouts')
        return [a // p for a in v]

    assert len(out) == k + 1 + d + 2 * len(frames)
    matrix = [list(map(int, line.split())) for line in out[k + 1 : k + 1 + d]]
    assert len({row[0] for row in matrix}) == 1
    normal = (matrix[0][0], [row[1:] for row in matrix])
    k += d
    received = [unpack(line) for line in out[k + 1 : k + 1 + len(frames)]]
    # The learner did not get x during its reads. Subsequent independent
    # projections of x must agree on every readable component.
    projected = [unpack(line) for line in out[k + 1 + len(frames) :]]
    assert received == projected
    return ranks[-1], projected, received, normal


def sections(binary, t, examples, ink, projected, mapped, normal, signed):
    den, matrix = normal
    sparse = [[(i, v) for i, v in enumerate(row) if v] for row in matrix]

    def apply(x):
        return [sum(x[i] * v for i, v in row) for row in sparse]

    def scaled(x):
        return [v * den for v in x]

    def ports(x):
        if signed:
            return [a for v in x for a in (max(v, 0), max(-v, 0))]
        assert min(x) >= 0
        return x

    assert matrix == list(map(list, zip(*matrix, strict=True)))
    assert all(apply(row) == scaled(row) for row in matrix)
    width = len(ports(scaled(projected[0])))
    header = f'{t} {width}'.encode()

    def lay(chart):
        return [
            (
                f,
                y,
                b' '.join(
                    cells(a for x in chart[i * t : (i + 1) * t] for a in ports(fn(x))).encode()
                    for fn in (scaled, apply)
                ),
            )
            for i, (f, y, _) in enumerate(examples)
        ]

    source, target = lay(projected), lay(mapped)
    folds = [1] if ink else sorted({f for f, _, _ in examples})

    def fit(f):
        teach = [str(y + 1).encode() + b' ' + x for s, y, x in source if s != f]
        ask = [b'0 ' + x for s, y, x in target if s == f]
        labels = [y for s, y, _ in target if s == f]
        batch = b'\n'.join([header, *teach, *ask]) + b'\n'
        p = subprocess.run([binary, 'sections'], input=batch, capture_output=True, check=True)
        rows = [tuple(map(int, line.split())) for line in p.stdout.splitlines()[len(teach) :]]
        assert len(rows) == len(labels) and len({r[3:] for r in rows}) == 1
        scores = [sum(r[j] == y for r, y in zip(rows, labels, strict=True)) for j in range(3)]
        wins, losses = rows[0][3:]
        chosen = int(wins > losses + (wins + losses).bit_length())
        assert all(r[0] == r[1 + chosen] for r in rows)
        return scores, sum(a != b for _, a, b, _, _ in rows), (wins, losses, chosen)

    with ThreadPoolExecutor(max_workers=2) as pool:
        scores, changed, choices = zip(*pool.map(fit, folds))
    final, first, second = map(sum, zip(*scores))
    print(
        f'sections unit={den} chosen={final} oblique={first} normal={second} changed={sum(changed)} records={choices}',
        flush=True,
    )


def trial(binary, t, examples, ink, train_chart, query_chart):
    folds = [1] if ink else sorted({f for f, _, _ in examples})
    width = len(train_chart[0])
    header = f'{t} {width}'.encode()

    def lay(chart):
        return [
            (f, y, cells(v for x in chart[i * t : (i + 1) * t] for v in x).encode())
            for i, (f, y, _) in enumerate(examples)
        ]

    taught, held = lay(train_chart), lay(query_chart)

    def fit(f):
        train = [r for r in taught if r[0] != f]
        test = [r for r in held if r[0] == f]
        ans = survey(binary, header, train, test)
        return [(a[0], y) for a, (_, y, _) in zip(ans, test, strict=True)]

    with ThreadPoolExecutor(max_workers=2) as pool:
        return [r for group in pool.map(fit, folds) for r in group]


def registration(binary, calibration, native, mode):
    """The learner receives two sequences at the same external ticks.
    Their relative delay, openings, masks and faults stay in the harness.
    """
    d = len(calibration[0])
    if d != 28 or len(calibration) != 40000:
        raise ValueError('expected the 2,500 native image charts')
    cuts = (10000, 15000)

    def phase(i):
        return sum(i >= t for t in cuts)

    fixed = mode in ('fixed', 'late')
    source = (
        calibration
        if fixed
        else [[v if j % 3 != phase(i) else 0 for j, v in enumerate(x)] for i, x in enumerate(calibration)]
    )
    faults = {'one': (25000,), 'witnessed': (25000,), 'twice': (25000, 28000)}.get(mode, ())
    lines = [f'{d} {d}']
    checkpoints = (64, 1024, 10000, 10100, 11000, 15000, 15200, 15800, 22500, 40000)
    for i, x in enumerate(source):
        lag = 35 if mode == 'late' else 3 if fixed else (3, -4, 7)[phase(i)]
        y = sensor(source[i - lag] if 0 <= i - lag < len(source) else [0] * d, 'mirrored')
        if i in faults:
            y[17] += 1
        lines.append('hear ' + cells(y + x))
        if i + 1 in checkpoints:
            lines.append('clock')
    if mode != 'late':
        lines.append('seal')
        lines.extend('read ' + cells(sensor(x, 'mirrored')) for x in native)
    opts = ['witnessed'] if mode in ('witnessed', 'twice') else []
    p = subprocess.run(
        [binary, 'align', *opts], input='\n'.join(lines) + '\n', text=True, capture_output=True, check=True
    )
    out = p.stdout.splitlines()
    readings = {}
    for t, line in zip(checkpoints, out[: len(checkpoints)], strict=True):
        tick, starts, up, down, shared, paid, failed, rank, lost, local = map(int, line.split())
        assert t == tick
        readings[t] = (up - down if shared else None, rank, lost)
        if mode in ('fixed', 'masked'):
            print(
                f'{mode} t={t} restarts={starts} delay={readings[t][0]} shared={shared} '
                f'local_lost={local} confirmed={paid} refuted={failed} spatial={rank}/{lost}',
                flush=True,
            )
    lag, rank, lost = readings[40000]
    if mode == 'late':
        assert lag is None and rank == 0
        print('late outside tested delays, no registration', flush=True)
        return
    if mode == 'fixed':
        assert lag == 3
    else:
        assert [readings[t][0] for t in (10000, 15000, 40000)] == [3, -4, 7]
    whole = 0
    for line, x in zip(out[len(checkpoints) :], native, strict=True):
        den, *v = map(int, line.split())
        whole += den > 0 and [den * z for z in x] == v
    # Whole compares the chosen representative with the original sensor.
    # With a nonzero lost subspace there is no claim of uniqueness.
    print(f'{mode} spatial={rank}/{lost} representative_equal={whole}/{len(native)}', flush=True)
    if mode in ('fixed', 'masked', 'witnessed'):
        assert (rank, lost, whole) == (d, 0, len(native))
    else:
        assert lost and whole < len(native)


def experiment(binary, path, mode):
    ink = mode == 'ink'
    shape, rows = read(path, False)
    t, d = map(int, shape.split())
    cal = [x[j : j + d] for s, f, _, x in rows if s != ink and (not s or f == 0) for j in range(0, len(x), d)]
    examples = [(f, y, x) for s, f, y, x in rows if s == ink]
    native = [x[j : j + d] for _, _, x in examples for j in range(0, len(x), d)]
    if mode == 'clock':
        for name in ('fixed', 'masked', 'one', 'witnessed', 'twice', 'late'):
            registration(binary, cal, native, name)
        return
    base = trial(binary, t, examples, ink, native, native)
    print('native', sum(y == p for p, y in base), 'of', len(base), flush=True)
    for name in ('weighted', 'mirrored', 'cycle', 'pairs'):
        observed = [sensor(x, name) for x in native]
        (known, lost, _), projected, mapped, normal = readout(binary, name, cal, native)
        assert known + lost == d and lost == {'weighted': 0, 'mirrored': 0, 'cycle': 1, 'pairs': d // 2}[name]
        if lost:
            sections(binary, t, examples, ink, projected, mapped, normal, name == 'cycle')
        if not lost:
            assert mapped == native
        if name == 'cycle':
            # In the chosen representative coordinate zero is zero.
            assert all(
                v == [a + (x[0] if i % 2 else -x[0]) for i, a in enumerate(x)]
                for x, v in zip(native, mapped, strict=True)
            )

            # Represent both directions as nonnegative channels of a pair.
            def halves(rows):
                return [[a for v in x for a in (max(v, 0), max(-v, 0))] for x in rows]

            projected, mapped = halves(projected), halves(mapped)
        if name == 'pairs':
            assert all(v == [a for p in y for a in (0, p)] for v, y in zip(mapped, observed, strict=True))
        familiar = trial(binary, t, examples, ink, observed, observed)
        # Comparison with a native fit given the changed instrument directly.
        opened = observed if name != 'pairs' else [[a for v in x for a in (v, v)] for x in observed]
        absent = trial(binary, t, examples, ink, native, opened)
        # Neither sensor reads the other's side at its time of use.
        shared = trial(binary, t, examples, ink, projected, mapped)
        same = sum(a == b for a, b in zip(base, shared, strict=True))
        scores = [sum(y == p for p, y in v) for v in (absent, shared, familiar)]
        print(
            f'{name} direct={scores[0]} quotient={scores[1]} same_sensor={scores[2]} same_choice={same}/{len(base)}',
            flush=True,
        )
        if not lost:
            assert base == shared
        (_, bad, _), _, _, _ = readout(binary, name, cal, [], True)
        assert bad == d


if __name__ == '__main__':
    if len(sys.argv) not in (3, 4) or (len(sys.argv) == 4 and sys.argv[3] not in ('ink', 'clock')):
        sys.exit(__doc__)
    experiment(Path(sys.argv[1]).resolve(), sys.argv[2], sys.argv[3] if len(sys.argv) == 4 else '')
