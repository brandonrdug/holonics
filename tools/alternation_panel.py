"""Shared names on one unmarked stream of equal-shaped turns.

python3 tools/alternation_panel.py build/transport joint.paths [ranks|return|strides] [options...]

Use "cohort inertia" for reassignment, "cohort stationary" for a single
graph, or e.g. "changes nearest" for sections. "strides" varies the
number of observations in each visit, without changing the examples.
For ranks every single turn has the same histogram. Equal values are
ordered by their location, so this is a change of chart too. For return,
use ink and its complement as two presentations, and revisit each sense
on the second half of its training examples. No fork or phase labels
are sent to the learner. Earlier questions test actual loss of recall.
"""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys

from sound_raster import LEVELS


def rank(cells):
    n = len(cells)
    out = [0] * n
    for pos, index in enumerate(sorted(range(n), key=cells.__getitem__)):
        out[index] = LEVELS * pos // n
    return out


def read(path, ranks):
    rows = []
    with open(path, 'rb') as f:
        shape = f.readline().strip()
        t, d = map(int, shape.split())
        for line in f:
            if not line.strip():
                continue
            s, fold, label, *x = map(int, line.split())
            if s not in (0, 1) or len(x) != t * d:
                raise ValueError('expected joint paths of two senses')
            rows.append((s, fold, label, rank(x) if ranks else x))
    return shape, rows


def run(binary, data, held, order, flags):
    shape, rows = data
    turns = [[], [], []]
    tests = [[], [], []]

    def add(out, index, label, x):
        out[index].append((index, label, ' '.join(map(str, x)).encode()))

    for s, f, y, x in rows:
        out = tests if (f != 0 if s else f == held) else turns
        add(out, s, y, x)
        if order == 'return' and s:
            # A chart involution on the input intensities, with no change to the target.
            add(out, 2, y, [255 - v for v in x])
    if order.startswith('stride-'):
        length = int(order.split('-')[1])
        interleaved = []
        for i in range(0, max(map(len, turns)), length):
            for t in turns[:2]:
                interleaved.extend(t[i : i + length])
        blocks = [interleaved]
    elif order == 'mixed':
        blocks = [[r for pair in zip(*turns[:2], strict=True) for r in pair]]
    elif order == 'return':
        blocks = [block[len(block) * q // 2 : len(block) * (q + 1) // 2] for q in range(2) for block in turns]
    elif order == 'speech-first':
        blocks = turns[:2]
    else:
        blocks = turns[1::-1]
    lines = [shape]
    checkpoints = []
    count = 3 if order == 'return' else 2
    for i, block in enumerate(blocks):
        lines.extend(str(y + 1).encode() + b' ' + x for _, y, x in block)
        questions = tests[:count] if i + 1 == len(blocks) else [tests[block[0][0]]]
        for batch in questions:
            checkpoints.append((len(lines) - 1, batch))
            lines.extend(b'0 ' + x for _, _, x in batch)
    mode = flags if flags[:1] == ['cohort'] else ['sheets', *flags]
    p = subprocess.run([binary, *mode], input=b'\n'.join(lines) + b'\n', check=True, capture_output=True)
    answers = p.stdout.splitlines()
    assert len(answers) == len(lines) - 1
    rows = []
    replies = {}
    for start, batch in checkpoints:
        pred = [list(map(int, x.split())) for x in answers[start : start + len(batch)]]
        replies[batch[0][0]] = tuple(a[0] for a in pred)
        scores = [sum(a[k] == y for a, (_, y, _) in zip(pred, batch, strict=True)) for k in range(3)]
        if mode[0] == 'cohort':
            scores[2] = max(a[3] for a in pred)
        rows.append((batch[0][0], len(pred), *scores, pred[0][4]))
    return rows, replies


def measure(binary, data, orders, flags):
    folds = sorted({f for s, f, _, _ in data[1] if s == 0})
    final = {}
    with ThreadPoolExecutor(max_workers=2) as workers:
        for order in orders:
            runs = list(workers.map(lambda f: run(binary, data, f, order, flags), folds))
            results = [r for r, _ in runs]
            final[order] = [q for _, q in runs]
            for i, stage in enumerate(zip(*results, strict=True)):
                sense = ('speech', 'ink', 'inverted')[stage[0][0]]
                n, granted, common, separate = (sum(row[k] for row in stage) for k in range(1, 5))
                rest = (
                    f'potential={common} max_pending={max(r[4] for r in stage)}'
                    if flags[:1] == ['cohort']
                    else f'common={common} local={separate}'
                )
                print(
                    f'{order} {i} {sense} n={n} chosen={granted} {rest} '
                    f'graphs={min(r[5] for r in stage)}..{max(r[5] for r in stage)} folds='
                    + ','.join(str(r[2]) for r in stage),
                    flush=True,
                )
    if 'speech-first' in final and 'ink-first' in final:
        for k in range(2):
            changed = []
            for a, b in zip(final['speech-first'], final['ink-first'], strict=True):
                changed.append(sum(i != j for i, j in zip(a[k], b[k], strict=True)))
            print('blocked changed', ('speech', 'ink')[k], sum(changed), changed)


if __name__ == '__main__':
    if len(sys.argv) < 3:
        sys.exit(__doc__)
    args = sys.argv[3:]
    mode = args.pop(0) if args and args[0] in ('ranks', 'return', 'strides') else ''
    orders = ['return'] if mode == 'return' else ['mixed', 'speech-first', 'ink-first']
    if mode == 'strides':
        orders = [f'stride-{n}' for n in (1, 23, 137, 521)]
    measure(Path(sys.argv[1]).resolve(), read(sys.argv[2], mode == 'ranks'), orders, args)
