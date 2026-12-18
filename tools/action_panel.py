"""Controlled changes, novel combinations and earned order.

    python3 tools/action_panel.py TRANSPORT NEW_DIR [cubes]

Every nonzero label belongs to a teaching frame. All other frames are
queries and the key is separate. Each run saves the full input, output,
reference labels and receiver counts. No external data required.
"""

import itertools
import subprocess
import sys
from collections import Counter
from pathlib import Path

import phase_panel as ph

# Arbitrary names on one five-state cycle. The receiver sees the
# coordinate positions, the observed symbols and the number of ports.
NAMES = (1, 3, 2, 4, 0)
LEVELS = ((0, 1, 3, 4, 2), (0, 4, 1, 2, 3), (0, 3, 2, 1, 4), (0, 1, 2, 1, 0), (0, 2, 3, 1, 4), (0, 3, 4, 4, 1))
N, Q = len(LEVELS), len(NAMES)


def ground(x):
    return (1 + sum(v[z] for z, v in zip(x, LEVELS, strict=True))) % Q


def label(x, law='plain'):
    """All laws agree on the calibration. An early and a late action also
    agree on the next set of five readings per affected triple.
    """
    k = ground(x)
    if law == 'plain' or not all(x[:3]):
        return NAMES[k]
    if law == 'inside':
        return NAMES[(k + 1) % Q]
    if law == 'early' and (x[3] or x[5]):
        head = ground((*x[:3], 0, 0, 0))
        anchor = NAMES.index((NAMES[head] + 1) % Q)
        return NAMES[(anchor + k - head) % Q]
    return (NAMES[k] + 1) % Q


def stars():
    """One coordinate moves against several backgrounds, with all
    coordinates at the origin or just one other already displaced.
    """
    for i in range(N):
        j = 0 if i else 1
        for b in range(Q):
            x = [0] * N
            x[j] = b
            yield tuple(x)
            for v in range(1, Q):
                x[i] = v
                yield tuple(x)
                x[i] = 0
                yield tuple(x)
        yield (0,) * N


def extra(count):
    return [(*abc, t // Q, t % Q, t // Q) for t in range(count) for abc in itertools.product(range(1, Q), repeat=3)]


def survey(binary, source, train, test, law='plain', mode='strict', folder=None):
    def row(y, x):
        return ' '.join(map(str, (y, *x)))

    assert set(train).isdisjoint(test) and len(test) == len(set(test))
    data = '\n'.join([f'{N} {Q}', *(row(1 + label(x, law), x) for x in train), *(row(0, x) for x in test)]) + '\n'
    args = [] if mode == 'strict' else [mode]
    r = subprocess.run([binary, 'actions', *args], input=data.encode(), check=True, capture_output=True)
    output = [tuple(map(int, t.split())) for t in r.stdout.splitlines()]
    assert len(output) == len(train) + len(test) and all(len(t) == 6 for t in output)
    if folder:
        (folder / (source + '.in')).write_text(data, encoding='utf-8')
        (folder / (source + '.key')).write_text(
            ''.join(row(1 + label(x, law), x) + '\n' for x in test), encoding='utf-8'
        )
        (folder / (source + '.out')).write_bytes(r.stdout)
        (folder / (source + '.err')).write_bytes(r.stderr)
    return output[len(train) :]


def summary(binary, folder):
    base = list(stars())
    seen = set(base)
    held = [x for x in itertools.product(range(Q), repeat=N) if x not in seen]
    assert len(seen) == 105 and len(held) == 15520
    assert len({len({label(x, law) for law in ('plain', 'inside', 'early', 'late')}) for x in base}) == 1
    assert all(label(x, 'early') == label(x, 'late') for x in extra(5))
    assert Counter(map(label, held)) == Counter({k: 3104 for k in range(Q)})
    print('teaching', len(base), 'unique', len(seen), 'novel', len(held))
    print('active', sorted(Counter(sum(v != 0 for v in x) for x in held).items()))

    def measure(name, stream, law='plain', mode='strict', local=False):
        asked = set(stream)
        test = [x for x in held if x not in asked]
        result = survey(binary, name, stream, test, law, mode, folder)
        for affected in (False, True) if local else (None,):
            subset = [(x, r) for x, r in zip(test, result, strict=True) if affected is None or all(x[:3]) == affected]
            hits = sum(r[0] == 1 + label(x, law) for x, r in subset)
            abstain = sum(not r[0] for x, r in subset)
            borrowed = sum(r[5] for x, r in subset)
            print(
                name,
                affected,
                'n=' + str(len(subset)),
                'correct=' + str(hits),
                'withheld=' + str(abstain),
                'wrong=' + str(len(subset) - abstain - hits),
                'provisional=' + str(borrowed),
                flush=True,
            )
        return result

    original = measure('base', base)
    reverse = measure('reverse', list(reversed(base)))
    assert [v[0] for v in original] == [v[0] for v in reverse]
    measure('sorted', sorted(base))
    measure('without-one', [x for x in base if x[2] == 0])
    for law in ('inside', 'late'):
        initial = measure(law + '-unannounced', base, law, 'strict', True)
        assert original == initial
        measure(law + '-one', base + extra(1), law, 'strict', True)
        measure(law + '-one-carry', base + extra(1), law, 'carry', True)
        measure(law + '-five', base + extra(5), law, 'strict', True)
    for law in ('early', 'late'):
        for n in (5, 10):
            measure(f'{law}-{n}-ordered', base + extra(n), law, 'ordered', True)

    # Classical controls. Modal answer of the closest distinct inputs in
    # Hamming distance, lowest label on a tie. Modular response differences
    # at each measured axis, in the raw alphabet or its supplied cyclic order.
    def nearest(x):
        dist = [sum(a != b for a, b in zip(x, z, strict=True)) for z in seen]
        m = min(dist)
        counts = Counter(label(z) for d, z in zip(dist, seen, strict=True) if d == m)
        return max(range(Q), key=lambda j: (counts[j], -j))

    def summed(x, names):
        origin = names.index(label((0,) * N))
        k = origin
        for i, v in enumerate(x):
            z = tuple(v if i == j else 0 for j in range(N))
            assert z in seen
            k += names.index(label(z)) - origin
        return names[k % Q]

    print('nearest', sum(nearest(x) == label(x) for x in held))
    for names in (tuple(range(Q)), NAMES):
        print('additive', names, sum(summed(x, names) == label(x) for x in held))


def tour(n, rotate):
    digits = ph.cycle(2, n, rotate)
    words = [sum(digits[(i + j) % len(digits)] << j for j in range(n)) for i in range(len(digits))]
    assert sorted(words) == list(range(2**n))
    return words


def cubes(binary, folder):
    for n in (2, 3, 4, 6, 8, 10, 12):
        teach, test = tour(n, False), tour(n, True)

        def event(x):
            bits = ' '.join(f'{j} {1 + ((x >> j) & 1)}' for j in range(n))
            return f'{n} {bits}\n1 {n} 0\n1 {n} {1 + x.bit_count() % 2}\n'

        data = (''.join(map(event, teach)) * 8 + ''.join(map(event, test))).encode()
        for mode in ['pairs', 'field'] if n <= 6 else ['field']:
            args = [] if mode == 'pairs' else [mode]
            r = subprocess.run([binary, 'prerequisites', *args], input=data, capture_output=True, check=True)
            name = f'{n}-{mode}'
            (folder / (name + '.in')).write_bytes(data)
            (folder / (name + '.out')).write_bytes(r.stdout)
            (folder / (name + '.err')).write_bytes(r.stderr)
            lines = r.stdout.splitlines()
            assert len(lines) == (n + 2) * len(test) * 9
            assert lines[n :: n + 2] == lines[n + 1 :: n + 2]
            last = lines[n :: n + 2][-len(test) :]
            rates = [int(line.split()[0]) for line in last]
            right = sum((p > 32768) == (v.bit_count() % 2) for p, v in zip(rates, test, strict=True))
            print(name, 'answers', right, 'of', len(test), 'abstentions', rates.count(0), flush=True)


if __name__ == '__main__':
    if len(sys.argv) not in (3, 4) or len(sys.argv) == 4 and sys.argv[3] != 'cubes':
        sys.exit(__doc__)
    dest = Path(sys.argv[2])
    dest.mkdir(parents=True, exist_ok=False)
    (summary if len(sys.argv) == 3 else cubes)(Path(sys.argv[1]).resolve(), dest)
