"""A finite normality control for a conditional forecast.

python3 tools/phase_panel.py build/transport [order|radices]

All cyclic words of the chosen length occur equally often in each voice
and in each pair. At one crossing the first two voices have sounded and
the third is still hidden. Compare the full and single-voice receivers
against equal probabilities. The middle passage covers every word over all eight triples.
No assertion about any infinite digit sequence follows.
"""

from collections import Counter
from pathlib import Path
import subprocess
import sys

from gesture_panel import log_bits


UNIT = 1 << 16


def cycle(radix, width, rotate=False):
    """A walk through each length-width word once, including the wrap."""
    edges = [radix] * radix ** (width - 1)
    path, out = [0], []
    while path:
        v = path[-1]
        if edges[v]:
            edges[v] -= 1
            label = (edges[v] + (v % radix if rotate else 0)) % radix
            path.append((radix * v + label) % len(edges))
        else:
            out.append(path.pop() % radix)
    # For width >= 2 the low digit of the arrival vertex is the edge.
    return out[-2::-1] if width >= 2 else list(range(radix))


def check_cycle(events, width):
    for cols in ((0,), (1,), (2,), (0, 1), (0, 2), (1, 2)):
        v = [tuple(e[k] for k in cols) for e in events]
        v += v[: width - 1]
        seen = Counter(tuple(v[t : t + width]) for t in range(len(events)))
        assert len(seen) == 2 ** (width * len(cols)) and len(set(seen.values())) == 1


def passage(width, rotate=False):
    if width < 1:
        raise ValueError('positive word width required')
    cells = cycle(4, width)
    same = [(x // 2, x % 2, int(x // 2 == x % 2)) for x in cells]
    free = [(x // 4, (x // 2) % 2, x % 2) for x in cycle(8, width, rotate)]
    other = [(a, b, 1 - y) for a, b, y in reversed(same)]
    # Orthogonal exposures in one common duration.
    for seq in (same, free, other):
        check_cycle(seq, width)
    wrapped = free + free[: width - 1]
    assert len({tuple(wrapped[t : t + width]) for t in range(len(free))}) == 8**width
    turns = len(free) // len(same)
    return [('together', same * (2 * turns)), ('free', free * 2), ('opposite', other * (2 * turns))]


def predict(binary, events, columns):
    data = [str(len(columns))]
    for e in events:
        fields = ' '.join(str(e[i]) for i in columns)
        data.append('0 ' + fields)
        data.append(str(e[-1] + 1) + ' ' + fields)
    p = subprocess.run([binary, 'exposure'], input='\n'.join(data) + '\n', text=True, check=True, capture_output=True)
    answers = [tuple(map(int, s.split())) for s in p.stdout.splitlines()]
    assert len(answers) == len(events) * 2 and answers[::2] == answers[1::2]
    return [(p, d, yes if y else no) for (p, d, no, yes), (_, _, y) in zip(answers[::2], events, strict=True)]


def fixed(events, columns):
    """A Laplace table on the full address. Carries its counts across changes."""
    seen, hits, out = Counter(), Counter(), []
    for e in events:
        key, world = tuple(e[i] for i in columns), e[-1]
        p = max(1, (hits[key] + 1) * UNIT // (seen[key] + 2))
        out.append(log_bits(UNIT) - log_bits(p if world else UNIT - p))
        seen[key] += 1
        hits[key] += world
    return out


def experiment(binary, width, rotate=False):
    blocks = passage(width, rotate)
    events = [x for _, rows in blocks for x in rows]
    results = []
    for cols in ((0,), (1,), (0, 1), (1, 0)):
        out = predict(binary, events, cols)
        table = fixed(events, cols)
        start = 0
        for name, rows in blocks:
            answers = out[start : start + len(rows)]
            cut = len(rows) // 2
            hits = sum((p > 32768) == bool(y) for (p, d, _), (_, _, y) in zip(answers[cut:], rows[cut:], strict=True))
            den = (len(rows) - cut) * UNIT
            price = sum(b for _, _, b in answers[cut:]) * 1_000_000 // den
            twin = sum(table[start + cut : start + len(rows)]) * 1_000_000 // den
            depth = Counter(d for _, d, _ in answers[cut:])
            assert all(0 < p < 65536 for p, _, _ in answers)
            results.append((''.join('ab'[i] for i in cols), name, len(rows) - cut, hits, price, depth[2], twin))
            start += len(rows)
    return results


def alphabet(q, rotate):
    """A different tour of the ordered pairs of two successive chords."""
    if q < 2:
        raise ValueError('need more than one letter')
    x = [(v // q, v % q, (v // q + v % q) % q) for v in cycle(q * q, 2, rotate)]
    for a, b in ((0, 1), (0, 2), (1, 2)):
        assert len({(x[i - 1][a], x[i - 1][b], u[a], u[b]) for i, u in enumerate(x)}) == q**4
    return x


def finite_receiver(binary, q, side):
    """One binary exposure per possible return, trained in one order.
    All held forecasts are made without updating. A single-cue reader
    also gets the preceding cue and the preceding correct return.
    """
    train, test = alphabet(q, False), alphabet(q, True)

    def fields(events):
        for i, x in enumerate(events):
            key = x[:2] if side is None else (x[side], events[i - 1][side], events[i - 1][2])
            yield ' '.join(map(str, key))

    # Train on whole periods, with at least the duration of one
    # phase in the order-four binary control.
    copies = (8192 + len(train) - 1) // len(train)
    teach = list(fields(train))
    held = list(fields(test))
    ask = ['0 ' + row for row in held]
    rates = []
    for digit in range(q):
        rows = [str(1 + int(x[2] == digit)) + ' ' + k for k, x in zip(teach, train, strict=True)]
        batch = [str(len(teach[0].split())), *(copies * rows), *ask]
        p = subprocess.run(
            [binary, 'exposure'], input='\n'.join(batch) + '\n', text=True, capture_output=True, check=True
        )
        replies = p.stdout.splitlines()
        assert len(replies) == len(batch) - 1
        rates.append([int(v.split()[0]) for v in replies[-len(test) :]])
    seen = Counter(teach)
    hits = Counter((key, x[2]) for key, x in zip(teach, train, strict=True))
    rows = [str(1 + x[2]) + ' ' + k for k, x in zip(teach, train, strict=True)]
    batch = [f'{len(teach[0].split())} {q}', *(copies * rows), *ask]

    def joint_bill(opts, restart=False):
        data = batch if not restart else [*batch[: -len(ask)], str(2 * sys.maxsize + 1), *ask]
        p = subprocess.run(
            [binary, 'partition', *opts], input='\n'.join(data) + '\n', text=True, capture_output=True, check=True
        )
        rows = p.stdout.splitlines()
        assert len(rows) == len(batch) - 1
        joint = [tuple(map(int, row.split()[1:])) for row in rows[-len(test) :]]
        assert all(len(r) == q and min(r) > 0 and sum(r) == UNIT for r in joint)
        paid = multi = 0
        for prices, (_, _, target) in zip(joint, test, strict=True):
            paid += max(range(q), key=prices.__getitem__) == target
            multi += log_bits(UNIT) - log_bits(prices[target])
        return paid, multi * 1_000_000 // (len(test) * UNIT)

    dynamic = joint_bill([])
    portable = joint_bill(['portable'])
    coupled = joint_bill(['coupled'])
    assert joint_bill(['coupled'], True) == portable
    right = shifted = cost = table = 0
    for quotes, (_, _, target), key in zip(zip(*rates, strict=True), test, held, strict=True):
        choice = max(range(q), key=quotes.__getitem__)
        right += choice == target
        shifted += choice == (target + 1) % q
        cost += log_bits(sum(quotes)) - log_bits(quotes[target])
        table += log_bits(copies * seen[key] + q) - log_bits(copies * hits[key, target] + 1)
    if side is not None:
        assert right * q == dynamic[0] * q == portable[0] * q == coupled[0] * q == len(test)
    return (
        copies * len(train),
        len(test),
        right,
        shifted,
        cost * 1_000_000 // (len(test) * UNIT),
        table * 1_000_000 // (len(test) * UNIT),
        *dynamic,
        *portable,
        *coupled,
    )


def crossing(binary, width, rotate):
    """Same history, changing rule. Ask the account before each return."""
    blocks = passage(width, rotate)
    stream = [x for _, b in blocks for x in b]
    lines = ['2 2']
    for a, b, y in stream:
        lines.extend((f'0 {a} {b}', f'{1 + y} {a} {b}'))
    scores = []
    for rule in ([], ['portable'], ['coupled']):
        p = subprocess.run(
            [binary, 'partition', *rule], input='\n'.join(lines) + '\n', text=True, capture_output=True, check=True
        )
        rows = [tuple(map(int, line.split())) for line in p.stdout.splitlines()]
        assert len(rows) == 2 * len(stream) and rows[::2] == rows[1::2]
        at = 0
        for name, seq in blocks:
            n = len(seq) // 2
            tests = rows[2 * (at + n) : 2 * (at + len(seq)) : 2]
            cost = right = 0
            for (d, p0, p1), (_, _, y) in zip(tests, seq[n:], strict=True):
                assert min(p0, p1) > 0 and p0 + p1 == UNIT
                cost += log_bits(UNIT) - log_bits(p1 if y else p0)
                right += (p1 > p0) == y
            scores.append((rule[0] if rule else 'local', name, n, right, cost * 1_000_000 // (n * UNIT)))
            at += len(seq)
    return scores


def radices(binary):
    for q in (2, 3, 5, 10):
        for label, side in (('A and past', 0), ('B and past', 1), ('both now', None)):
            train, n, hits, shifted, cost, twin, paid, multi, frozen, stable, live, duet = finite_receiver(
                binary, q, side
            )
            print(
                f'base={q} {label} taught={train} held={n} right={hits} shifted={shifted} '
                f'microbits={cost} fixed_table={twin} partition_right={paid} partition_microbits={multi} '
                f'portable_right={frozen} portable_microbits={stable} '
                f'coupled_right={live} coupled_microbits={duet}'
            )

    for rotate in (False, True):
        for rule, name, n, right, price in crossing(binary, 4, rotate):
            print(f'rotated={rotate} {rule} {name} right={right}/{n} microbits={price}')


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[2] == 'radices':
        radices(Path(sys.argv[1]).resolve())
        sys.exit(0)
    if len(sys.argv) not in (2, 3):
        sys.exit(__doc__)
    for rotate in (False, True):
        print("Middle order", "rotated" if rotate else "fixed")
        width = int(sys.argv[2]) if len(sys.argv) > 2 else 4
        for label, name, n, hits, price, joint, twin in experiment(Path(sys.argv[1]).resolve(), width, rotate):
            print(f'{label} {name} n={n} right={hits} microbits={price} both={joint} fixed_table={twin}')
