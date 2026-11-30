#!/usr/bin/env -S python3 -I
"""Controls of row_span.py on a drawn state (a learner text and a codec written here; no saved state is read).

  classes   a codec's void keeps its class and the units after it stand one class on;
  read      the three encodings are read from the head of the material line, whatever follows them;
  planted   letters planted inside the digits' span read 1.000 inside it and a digit reads under 1 inside the other nine; capitals
            drawn free of every other row read near the floor K / D inside the digits; the ruler's own planted row reads 1.000
            and its drawn rows near the floor;
  cosine    a set planted on one shared direction reads a cosine near 1 with itself and near 0 with a set drawn free.
"""
import os
import sys
import tempfile

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import row_span as rs  # noqa: E402

PASSED = []


def check(name, condition):
    if not condition:
        raise SystemExit(f"FAILED {name}")
    PASSED.append(name)


def fields(line):
    return dict(w.split('=', 1) for w in line.split()[1:] if '=' in w)


def main():
    rng = np.random.default_rng(7)
    a, d = 70, 96
    # units: the bytes of the five sets and a line feed; the void kept at class 5
    text = '\n' + ''.join(s for _, s in rs.SETS)
    units, void = [ord(c) for c in text], 5
    cls = {u: (i if i < void else i + 1) for i, u in enumerate(units)}
    block = np.zeros((a + 1, d))
    rows = lambda s: [cls[ord(c)] for c in s]  # noqa: E731
    digits, lower, capitals, opening, closing = (s for _, s in rs.SETS)
    block[rows(digits)] = rng.normal(size=(10, d)) * 1000
    block[rows(lower)] = rng.normal(size=(26, 10)) @ block[rows(digits)]          # inside the digits' span
    block[rows(capitals)] = rng.normal(size=(26, d)) * 1000                        # free of every other row
    shared = rng.normal(size=d) * 1000
    block[rows(opening)] = shared + rng.normal(size=(3, d))                        # one shared direction
    block[rows(closing)] = rng.normal(size=(3, d)) * 1000
    block[cls[ord('\n')]] = rng.normal(size=d) * 1000
    material = np.concatenate([np.rint(block).ravel()] * 3 + [np.arange(500)]).astype(np.int64)
    with tempfile.TemporaryDirectory() as tmp:
        state, codec = os.path.join(tmp, 'STATE'), os.path.join(tmp, 'CODEC')
        open(state, 'w').write(f'hnn-field-learner-v3 12 0 0 -\nhnn-field-v14 {a} {d} 4 8 2 16 4 4 16 1 0\n'
                               + ' '.join(map(str, material)) + '\nparts 0\n')
        open(codec, 'w').write(f'field-codec-v3 9 {void}\n' + ' '.join(map(str, units)) + '\n')
        got_cls, got_void = rs.classes(codec)
        check('classes', got_cls == cls and got_void == void and got_cls[units[void]] == void + 1)
        blocks, alphabet = rs.read_rows(state)
        check('read', alphabet == a and blocks.shape == (3, a + 1, d) and np.array_equal(blocks[2], np.rint(block)))
        lines = []
        rs.report(blocks, alphabet, got_cls, got_void, out=lines.append)
    stored = [ln for ln in lines if 'block=E rows=stored' in ln]
    sets = {fields(ln)['set']: fields(ln) for ln in stored if ln.startswith('ROW_SPAN_SETS')}
    check('planted letters', float(sets['lowercase']['inside_digits']) > 0.999)
    check('a digit inside the other nine', float(sets['digits']['inside_own_rest']) < 0.5)
    check('free capitals at the floor', abs(float(sets['capitals']['inside_digits']) - 10 / d) < 0.06)
    planted = fields(next(ln for ln in stored if ln.startswith('ROW_SPAN_PLANTED')))
    check('the planted row', float(planted['planted']) > 0.999 and abs(float(planted['drawn']) - float(planted['floor'])) < 0.05)
    cosines = fields(next(ln for ln in stored if ln.startswith('ROW_SPAN_COSINE')))
    check('cosine', float(cosines['opening:opening']) > 0.99 and abs(float(cosines['opening:closing'])) < 0.4)
    check('six lines a block', len(lines) == 3 * 2 * (4 + len(rs.SETS)))
    print(f'{len(PASSED)} controls pass')


if __name__ == '__main__':
    main()
