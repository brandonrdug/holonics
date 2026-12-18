"""Data-free controls for transport. Optional second argument tests a real card, too."""

import contextlib
import io
import itertools
import re
import subprocess
import sys

import numpy as np

import gesture_panel as senses
import return_panel as words


def run(binary, mode, data, *args):
    return subprocess.run([binary, mode, *args], input=data, stdout=subprocess.PIPE, check=True).stdout


def audio():
    assert senses.EDGES.size == senses.BANDS
    x = np.zeros((3, senses.WINDOW), dtype=np.int64)
    x[1, 128] = 1000
    x[2] = np.tile([32767, 0, -32768, 0], 64)
    p = senses.spectrum(x)
    assert not p[0].any() and not senses.sound(p[:1]).any()
    assert np.array_equal(p[1], 1000000 * np.diff(np.append(senses.EDGES, 127)))
    assert senses.EDGES[p[2].argmax()] <= 63 < senses.EDGES[p[2].argmax() + 1]
    assert np.array_equal(senses.spectrum(x[1:]), p[1:])
    assert np.array_equal(senses.stretch(np.array([[0], [12]]), 3).flatten(), [0, 6, 12])
    assert all(senses.log_bits(1 << i) == i << 16 for i in range(16))


def symbols(binary):
    for varied in (False, True):
        with contextlib.redirect_stdout(io.StringIO()):
            counts = words.test(
                binary,
                itertools.chain(words.relations(varied), words.shells()),
                itertools.chain(words.questions(), words.closures()),
            )
        for group in ("flat", "swap", "interrupted"):
            assert counts[group]["right"] == 1024 and counts[group]["pooled"] == 512
        assert counts["gap"]["right"] == (1024 if varied else 512)
        assert counts["interrupted"]["unreduced"] == 256
        assert counts["after-close"]["right"] == 756 and counts["returned"]["silent"] == 12
    # Opening a second pair, then crossing, leaves it open. A previously paired
    # column separates on the first contradictory stretch. Queries cannot teach.
    stream = b"2 0 1\n2 2 3\n0 4 0 2 1 42\n0 1 0\n0 1 0\n1 0\n0 1 0\n"
    lines = run(binary, "stream", stream, "original").splitlines()
    assert [int(line.split()[3]) for line in lines] == [4, 2, 2, 0]
    assert lines[1] == lines[2]


def panel(binary, card):
    # An odd number of rows, non-power-of-two time and a zero path. Identity of each queried
    # example with its training mate makes a held-out label reversal an exact negative control.
    def data(reverse):
        rows = ["9 5"]
        for fold, a in itertools.product((1, 2), range(2)):
            r = [(i * i + (i // 5) * a * 19 + i % 7) % 113 for i in range(45)]
            rows.append(" ".join(map(str, [0, fold, a ^ (reverse and fold == 2), *r])))
        rows += ["1 0 0" + " 0" * 45, "1 0 1" + " 1" * 45, "1 1 1" + " 2" * 45]
        return ("\n".join(rows) + "\n").encode()

    for swapped in (False, True):
        raw = data(swapped)
        result = run(binary, "panel", raw, "card=here")
        if card:
            assert run(binary, "panel", raw, "card") == result
        line = next(r for r in result.splitlines() if r.startswith(b"raw+area sound "))
        assert (b"0/4" if swapped else b"4/4") in line, line


def retention(binary):
    import preservation_panel as pp

    with contextlib.redirect_stdout(io.StringIO()):
        arms = pp.dialogue(binary)
        same, distinct, stale, again = pp.collision(binary)
    assert arms['old-shared']['flat']['right'] == 0
    assert arms['one-shared']['flat']['right'] == 512
    for case in ('shared', 'unfamiliar', 'damaged', 'long-damaged'):
        for group in ('flat', 'swap', 'interrupted'):
            assert arms[case][group]['right'] == 1024, (case, group)
        assert arms[case]['after-close']['right'] == 756
    assert arms['old-damaged']['after-close']['right'] == 512
    assert arms['learn']['restore']['right'] == arms['learn']['keep']['right'] == 32
    assert arms['cut']['keep']['right'] == 0
    assert [r[0][3] for r in (same, distinct, stale, again)] == [0, 2, 0, 2]
    assert distinct[2] == stale[2][:30] == again[2][:30]
    for case in (distinct, again):
        assert [row[0] for row in case[1]] == [0, 1]
        assert case[1][0][5:7] == case[1][1][5:7]  # equal global summaries
    assert [row[0] for row in stale[1]] == [0, 0]
    # Unit sphere change, no modality marker. Inspect the released fit
    # against the same read before sealing it, with both directions used.
    shapes = [b' '.join([a] * 8) for a in (b'5 0', b'0 5')]
    train = [b'1 ' + shapes[0]] * 60 + [b'2 ' + shapes[1]] * 60
    policy, ans, seq = pp.replay(binary, b'8 2 2', train, shapes)
    assert policy[2] > 1 and [r[0] for r in ans] == [0, 1]
    assert policy[7] < policy[6]
    # This comparison is causal even when the current teaching label changes.
    _, _, other = pp.replay(binary, b'8 2 2', train[:-1] + [b'1 ' + shapes[1]], shapes)
    assert seq == other
    data = b'ababcde\x00kz' * 80
    assert run(binary, "ages", data, "write") == run(binary, "ages", data, "write")


def conditional(binary):
    import phase_panel as pp

    # Equal marginal word counts and two orders of the same middle cover.
    # The two-field address can earn a place past an unaffordable prefix.
    for rotate in (False, True):
        rows = pp.experiment(binary, 3, rotate)
        for label, phase, n, hits, price, both, _ in rows:
            if len(label) == 1:
                assert 990000 < price < 1010000 and both == 0
            elif phase == "free":
                assert both == (0 if rotate else 56)
            else:
                assert hits == both == n and price < 500000
    # No ordering or magnitude of a field value participates in an address.
    rows = [x for _, block in pp.passage(3) for x in block]
    changed = [(b + 720, 17 - a, y) for a, b, y in rows]
    assert pp.predict(binary, rows, (0, 1)) == pp.predict(binary, changed, (1, 0))
    for q in (2, 3, 5, 10):
        for side in (0, 1, None):
            _, n, right, shifted, _, _, shared, _, frozen, _, coupled, _ = pp.finite_receiver(binary, q, side)
            assert right == shared == frozen == coupled == (n if side is None else n // q)
            assert shifted == (0 if side is None else n // q)

    # A window changes only which observations are counted as partial.
    # Real observations advance the same clocks in the same order.
    stream = (b'ab\x00\x01ab\x00\x01caab\x00\x01' * 30 + b'xyzab\x00\x01' * 50) * 4

    def entries(n, offset):
        encoded = bytes(x + offset for x in stream)
        rows = run(binary, 'entrances', encoded, str(offset), '2', str(n)).splitlines()
        return rows[:3], rows[3:]

    full, part = entries(5, 0)
    assert (full, part) == entries(5, 31)
    assert full == entries(127, 0)[0] and part != entries(127, 0)[1]
    expected = sum(x > 1 for x in stream[:-1])
    assert all(f'n={expected} '.encode() in row and b'/560 ' in row for row in full)


def partitions(binary):
    """Compare the streaming tree to a batch count calculation."""
    from collections import Counter, defaultdict
    from phase_panel import UNIT, crossing

    def bill(data, m):
        counts = Counter(y for key, y in data)
        direct = sum(senses.log_bits(m + i) for i in range(len(data))) - sum(
            senses.log_bits(i + 1) for count in counts.values() for i in range(count)
        )
        if not data[0][0]:
            return direct
        groups = defaultdict(list)
        for key, y in data:
            groups[key[0]].append((key[1:], y))
        return UNIT + min(direct, sum(bill(values, m) for values in groups.values()))

    def emit(ports, examples, questions, mode):
        header = f'{len(questions[0])} {ports}'
        rows = [header]
        for x, y in examples:
            fields = ' '.join(map(str, x))
            rows.extend(['0 ' + fields, str(y + 1) + ' ' + fields])
        rows.extend('0 ' + ' '.join(map(str, x)) for x in questions)
        p = subprocess.run(
            [binary, 'partition', *mode], input='\n'.join(rows) + '\n', text=True, capture_output=True, check=True
        )
        answers = list(map(str.split, p.stdout.splitlines()))
        assert len(answers) == len(rows) - 1
        cut = 2 * len(examples)
        assert answers[:cut:2] == answers[1:cut:2]
        for d, *weights in answers:
            shares = list(map(int, weights))
            assert len(shares) == ports and min(shares) > 0 and sum(shares) == UNIT
        return answers[cut:], p.stderr

    questions = list(itertools.product(range(5), range(8), range(3)))
    for m in (2, 3, 11):
        data = [((i % 4, (i // 4) % 7, (i // 28) % 2), (i % 4 + (i // 4) % 7 + i // 113) % m) for i in range(455)]
        ans, receipt = emit(m, data, questions, ['portable'])
        assert int(re.search(r'cost=(\d+)', receipt)[1]) == bill(data, m)
        for v in (data[::-1], sorted(data), data[::2] + data[1::2]):
            assert emit(m, v, questions, ['portable']) == (ans, receipt)
    # The two clocks can disagree on an unannounced change of law.
    for rotation in (False, True):
        result = {name: (right, n) for name, step, n, right, _ in crossing(binary, 3, rotation) if step == 'opposite'}
        assert result['coupled'] == result['local']
        assert result['local'][0] > result['portable'][0]


def cohorts(binary):
    # The two shapes have identical histograms. Their response to the
    # alternating part has opposite polarity in the two pairs of columns.
    def one(s, y):
        return [15 * (i % 4 == 2 * s) + int(i % 4 == 2 * s + 1 and (i // 4) % 2 == y) for i in range(32)]

    def encode(s, y, label):
        return ' '.join(map(str, (label, *one(s, y)))).encode()

    questions = [encode(s, y, 0) for s, y in itertools.product(range(2), repeat=2)]
    assert len({tuple(sorted(one(s, y))) for s, y in itertools.product(range(2), repeat=2)}) == 1
    for k in (199, 296):
        streams = [[encode(s, i % 2, 1 + ((i % 2) ^ s)) for i in range(k)] for s in range(2)]
        for order, rows in enumerate(
            (streams[0] + streams[1], streams[1] + streams[0], list(itertools.chain.from_iterable(zip(*streams))))
        ):
            # Repeat an unlabelled question. It cannot settle a pending
            # interval, found a population or enter the motion ledger.
            data = b'\n'.join([b'8 4', *rows, *questions, *questions])
            p = subprocess.run([binary, 'cohort', 'inertia'], input=data, capture_output=True, check=True)
            a = p.stdout.splitlines()
            assert a[-8:-4] == a[-4:] and [int(v.split()[0]) for v in a[-4:]] == [0, 1, 1, 0]
            assert all(v.split()[4] == b'2' for v in a[-4:])
            if k == 199 and order != 2:
                # Five turns from the previous interval and 64 from this
                # one. A single-interval correction cannot reach the five.
                assert b'split at=268 graphs=2 moved=69 reversed=69' in p.stderr
    # A return can alter only the future. The query at that turn and the
    # decision to divide depend on geometry alone.
    altered = [b'1 ' + r.split(b' ', 1)[1] for r in rows]

    def control(examples):
        data = b'\n'.join([b'8 4', *examples])
        out = subprocess.run([binary, 'cohort', 'inertia'], input=data, capture_output=True, check=True)
        return [s.split() for s in out.stdout.splitlines()]

    left, right = control(rows), control(altered)
    assert left[0] == right[0] and [a[2:] for a in left] == [b[2:] for b in right]


def prerequisites(binary):
    """Independent calculation from the past event rows. Recompute every
    quoted code from its cell totals without simulating a bit field.
    """
    import functools
    from collections import defaultdict
    import phase_panel as pp
    import prerequisite_panel as pr

    @functools.cache
    def price(zero, one):
        return (
            sum(senses.log_bits(j + 2) for j in range(zero + one))
            - sum(senses.log_bits(j + 1) for j in range(zero))
            - sum(senses.log_bits(j + 1) for j in range(one))
        )

    def turn(t, hidden):
        return ' '.join([str(len(t)), *(f'{x} {0 if hidden else y + 1}' for x, y in t)])

    def twin(turns, mode):
        tables = defaultdict(dict)
        for tick, t in enumerate(turns):
            old = turns[tick - tick.bit_length() : tick]
            for target, y in t:
                kept = {}
                for earlier in reversed(old):
                    if mode != 'continuous' and any(a == target for a, _ in earlier):
                        break
                    for a, v in earlier:
                        kept.setdefault(a, v)
                choice, best = (0, 0, 0, 0, 0), 0
                for i, j in itertools.chain(
                    itertools.combinations(sorted(kept), 2) if mode != 'single' else (),
                    ((i, None) for i in sorted(kept)),
                ):
                    cells = tables[target].setdefault((i, j), defaultdict(lambda: [0, 0]))
                    x = (kept[i], kept[j]) if j is not None else (kept[i],)
                    z, o = cells[x]
                    charge = 1 + 2 * (i + 1).bit_length() + (0 if j is None else 2 * (j + 1).bit_length())
                    direct = price(*map(sum, zip(*cells.values(), strict=True)))
                    profit = direct - sum(price(*c) for c in cells.values()) - (charge << 16)
                    n = z + o
                    ids = (i + 1, 0 if j is None else j + 1)
                    priority = (ids[0], ids[1] or 2**64)
                    if n > n.bit_length() and (
                        profit > best or profit == best > 0 and priority < (choice[3], choice[4] or 2**64)
                    ):
                        best = profit
                        choice = ((o + 1) * 65536 // (n + 2), int(o - z > n.bit_length()), profit, *ids)
                    cells[x][y] += 1
                yield choice

    turns = []
    for i, k in enumerate(pp.cycle(4, 3) * 3):
        a, b = divmod(k, 2)
        turns.extend([[(7, a), (2, 1 - a)], [(0, b)], [(6, a ^ b), (4, int(i % 3 == 1))]])
    turns += [[(0, 0)], [(0, 1)], [(6, 0)], [(6, 1)], [(3, 1)]]
    for mode in ('local', 'single', 'continuous'):
        data = '\n'.join(phase for t in turns for phase in (turn(t, True), turn(t, False)))
        args = [] if mode == 'local' else [mode]
        output = iter(run(binary, 'prerequisites', data.encode(), *args).splitlines())
        expected = iter(twin(turns, mode))
        for t in turns:
            answer = [next(expected) for _ in t]
            for _ in range(2):
                assert [tuple(map(int, next(output).split())) for _ in t] == answer
        assert next(output, None) is None
    # More than one carrier word, including a simultaneous input spanning
    # their boundary. Last observations of both cues matter.
    many = []
    for k in pp.cycle(4, 3) * 2:
        a, b = divmod(k, 2)
        many.extend([[(j, a if j == 0 else b if j == 67 else 0) for j in range(68)], [(68, a ^ b)]])
    # Restrict this control to a few wide turns appended to ordinary hearing.
    many = [[a[0], a[-1]] if len(a) > 1 else a for a in many[:-2]] + many[-2:]

    def last(flip):
        data = '\n'.join(turn(t[::-1] if flip else t, False) for t in many)
        return run(binary, 'prerequisites', data.encode()).splitlines()[-1]

    assert last(False) == last(True)
    assert list(map(int, last(False).split()))[-2:] == [1, 68]

    qs = pr.questions()
    assert len(qs) == 96 and len({p for _, p, _, _ in qs}) == 96
    for law in ('agree', 'differ', 'free'):
        history = pr.lesson(law)
        assert all(p not in history and a != b for _, p, a, b in qs)
        endings = [pr.ending(law, x, y) for x, y in itertools.product(range(2), repeat=2)]
        assert len({len(s) for s in endings}) == 1 and all('called' not in s for s in endings)


def action_checks(binary):
    import action_panel as ap
    import prerequisite_panel as pr

    # Added readings cannot change what the same bare question just saw.
    train = list(ap.stars())
    assert len(set(train)) == 105
    all_laws = ('plain', 'inside', 'early', 'late')
    assert all(len({ap.label(x, law) for law in all_laws}) == 1 for x in train)
    assert all(ap.label(x, 'early') == ap.label(x, 'late') for x in ap.extra(5))
    extended = train + ap.extra(10)
    # A completely different address and output naming, preserving equality alone.
    normal = None
    for relabel in (False, True):
        lines = ['6 5']
        for x in extended:
            symbols = [str((i + 3) * (x[i] + 7)) if relabel else str(x[i]) for i in range(6)]
            fields = ' '.join(symbols[::-1] if relabel else symbols)
            y = ap.label(x, 'late')
            lines += ['0 ' + fields, str(1 + (4 - y if relabel else y)) + ' ' + fields]
        result = run(binary, 'actions', '\n'.join(lines).encode(), 'ordered').splitlines()
        assert result[::2] == result[1::2]
        states = [int(a.split()[0]) for a in result[::2]]
        if relabel:
            assert [6 - s if s else 0 for s in states] == normal
        else:
            normal = states

    active = [(1, 2, 3, a, b, c) for a, b, c in itertools.product(range(2, 5), range(5), range(5))]
    older = [(0, 2, 3, a, b, c) for _, _, _, a, b, c in active]
    points = active + older
    for law, count, mode in [
        ('plain', 0, 'strict'),
        ('inside', 1, 'carry'),
        ('inside', 5, 'strict'),
        ('early', 10, 'ordered'),
        ('late', 10, 'ordered'),
    ]:
        answers = ap.survey(binary, '', train + ap.extra(count), points, law, mode)
        assert all(r[0] == 1 + ap.label(x, law) for x, r in zip(points, answers, strict=True))
        assert all((r[5] == 1) == (mode == 'carry' and all(x[:3])) for x, r in zip(points, answers, strict=True))
    # Unseen, partial, incompatible, noncommuting, or two unpriced choices.
    for law, count, code in [('inside', 1, 5), ('late', 5, 4)]:
        answers = ap.survey(binary, '', train + ap.extra(count), points, law)
        assert all(r[1] == (code if all(x[:3]) else 0) for x, r in zip(points, answers, strict=True))
    # Only one missing map can receive a correction. Discover a
    # conflicting smaller face after a larger one. It must replace
    # the obsolete source and make the larger route unavailable.
    seq = [(x, ap.label(x)) for x in train]
    wider = (1, 1, 1, 0, 1, 0)
    inner = (1, 1, 1, 0, 0, 0)
    seq += [(wider, ap.label(wider, 'inside')), (inner, ap.label(inner, 'inside'))]
    seq += [(x, ap.label(x, 'inside')) for x in [(1, 1, 1, 0, z, 0) for z in range(1, 5)]]
    lines = ['6 5'] + [' '.join(map(str, (1 + y, *x))) for x, y in seq] + ['0 1 1 1 0 1 0']
    last = run(binary, 'actions', '\n'.join(lines).encode()).splitlines()[-1]
    state, why, _, _, groups, _ = map(int, last.split())
    assert state == 1 + ap.label(wider, 'inside') and not why and groups == 1

    for raw, code in [(b'1 2\n1 0\n0 1\n', 1), (b'1 2\n1 0\n2 1\n0 1\n', 2), (b'1 2\n1 0\n2 1\n1 0\n1 1\n0 1\n', 3)]:
        reply = run(binary, 'actions', raw).splitlines()[-1]
        assert list(map(int, reply.split()[:2])) == [0, code]
    # Two disjoint unfinished corrections cannot teach each other.
    lines = ['6 5'] + [' '.join(map(str, (1 + ap.label(x), *x))) for x in train]
    a, b = (1, 1, 1, 0, 0, 0), (0, 0, 0, 1, 1, 1)
    for x in (a, b):
        lines.append(' '.join(map(str, (1 + (ap.label(x) + 1) % 5, *x))))
    lines += ['0 1 1 1 1 1 1', '1 1 1 1 1 1 1', '0 1 1 1 1 1 1']
    replies = run(binary, 'actions', '\n'.join(lines).encode()).splitlines()[-3:]
    assert len(set(replies)) == 1 and replies[0].startswith(b'0 5 ')

    omissions = set()
    for pilot in range(3):
        for offset in range(8):
            if offset & (1 << pilot):
                continue
            path, held = pr.routes(pilot, offset)
            assert len(path) == 128 and len(set(path)) == 6 and set(held).isdisjoint(path)
            assert len({pr.advances(x, 'faces') for x in held}) == 2
            omissions.add(tuple(held))
    assert len(omissions) == 12
    for width in (2, 3, 4):
        words = ap.tour(width, False)
        lines = []
        for x in words * 10:
            lines.append(str(width) + ' ' + ' '.join(f'{i} {1 + ((x >> i) & 1)}' for i in range(width)))
            lines += [f'1 {width} 0', f'1 {width} {1 + x.bit_count() % 2}']
        for mode in ('field', 'events', 'actions'):
            out = run(binary, 'prerequisites', '\n'.join(lines).encode(), mode).splitlines()
            assert out[width :: width + 2] == out[width + 1 :: width + 2]
            if mode == 'field':
                assert [int(v.split()[0]) > 32768 for v in out[width :: width + 2][-len(words) :]] == [
                    bool(x.bit_count() % 2) for x in words
                ]

    # Splitting one multi-bit observation into several independent
    # changes is an intervention in the event structure.
    path, held = pr.routes(0, 0)
    for mode in ('events', 'actions'):
        lines = []
        for x in path + held:
            for i in range(3):
                bit = (x >> i) & 1
                lines.append(f'2 {2 * i} {bit + 1} {2 * i + 1} {2 - bit}')
            lines.append('1 6 0')
            if x not in held:
                lines.append(f'1 6 {1 + int(pr.advances(x, "faces"))}')
        out = run(binary, 'prerequisites', '\n'.join(lines).encode(), mode).splitlines()
        if mode == 'actions':
            for row, x in zip([out[-8], out[-1]], held, strict=True):
                p, ready, _, m, d = map(int, row.split())
                assert p and bool(ready) == pr.advances(x, 'faces') and m == 3 and d >= 2


def panel_builders(binary):
    import alternation_panel as ap
    import comparison_panel as cp
    import crossing_panel as xp

    # Same intensity histogram, stable ordering of equal input levels.
    assert sorted(ap.rank([8] * 16)) == sorted(ap.rank(list(range(16))))
    probes = list(xp.bridges())
    assert len(probes) == len({p for _, p, _ in probes}) == 384
    assert all(text.count(y) == 1 for _, text, y in probes)
    trials = list(xp.contrasts())
    assert len(trials) == len({p for _, p, _ in trials}) == 384
    for kind in ('cue', 'rewire', 'either'):
        group = [(p, y) for k, p, y in trials if k.startswith(kind + ':')]
        names = [y for _, y in group]
        assert len(set(names)) == 16 and all(names.count(y) == 8 for y in names)
        for (a, u), (b, v) in zip(group[::2], group[1::2], strict=True):
            assert u != v and a.count(u) == b.count(v) == 1
            if kind == 'rewire':
                assert a.split('.')[-1] == b.split('.')[-1]
            else:
                assert a.split('.')[:-1] == b.split('.')[:-1]
    changed = list(xp.transfer())
    assert len(changed) == len({p for _, p, _ in changed}) == 256
    assert len({p for _, p, _ in probes + trials + changed}) == 1024
    forward, normal = xp.directed_data(False)
    reverse, reflected = xp.directed_data(True)
    assert forward != reverse
    assert [r[:2] for r in normal] == [r[:2] for r in reflected]
    assert sum(a[2] != b[2] for a, b in zip(normal, reflected, strict=True)) == 96
    assert all(
        text + answer not in world
        for rows, world in ((normal, forward), (reflected, reverse))
        for _, text, answer in rows
    )
    # A negative label control for a readout with growing output ports.
    turns = [(0, i % 2, b'1 0 1 0 1 0 1 0' if i % 2 else b'0 1 0 1 0 1 0 1') for i in range(16)]
    answers = cp.survey(binary, b'4 2', turns, turns[:2])
    assert [x[0] for x in answers] == [0, 1]
    assert answers == cp.survey(binary, b'4 2', turns, [(s, y + 5, x) for s, y, x in turns[:2]])


def relations(binary):
    from fractions import Fraction
    from relation_panel import sensor

    def reduced(rows):
        # Independent batch reduction, dividing through at each pivot.
        mat = [list(map(Fraction, row)) for row in rows]
        pivots = []
        for j in range(len(mat[0])):
            at = len(pivots)
            k = next((i for i in range(at, len(mat)) if mat[i][j]), None)
            if k is None:
                continue
            mat[k], mat[at] = mat[at], mat[k]
            p = mat[at][j]
            mat[at] = [v / p for v in mat[at]]
            for i, row in enumerate(mat):
                if i != at and row[j]:
                    mat[i] = [v - w * row[j] for v, w in zip(row, mat[at], strict=True)]
            pivots.append(j)
        return list(zip(pivots, mat))

    def orthogonal(rows, d):
        basis = reduced(rows or [[0] * d])
        pivots = {j for j, _ in basis}
        result = []
        for i in range(d):
            if i not in pivots:
                v = [Fraction(j == i) for j in range(d)]
                for j, x in basis:
                    v[j] = -x[i]
                result.append(v)
        return result

    def check(m, n, rows, big=False, witnessed=False):
        if witnessed:
            # Intersect the spans obtained by literally deleting one
            # observation at a time, via the sum of their annihilators.
            forms = [v for i in range(len(rows)) for v in orthogonal(rows[:i] + rows[i + 1 :], m + n)]
            basis = reduced(orthogonal(forms, m + n) or [[0] * (m + n)])
        else:
            basis = reduced(rows)
        hidden = [a[m:] for j, a in basis if j >= m]

        def residual(row):
            z = row[:]
            for j, u in basis:
                z = [a - b * row[j] for a, b in zip(z, u, strict=True)]
            return z

        def fields(v):
            return ' '.join(map(str, v))

        tests, expected = ['rank'], []
        for x in [list(range(1, n + 1)), rows[-1][m:]]:
            tests.append('project ' + fields(x))
            expected.append(residual([0] * m + x)[m:])
        for y in [list(range(1, m + 1)), rows[-1][:m], [0] * m]:
            tests.append('read ' + fields(y))
            v = residual(y + [0] * n)
            expected.append(None if any(v[:m]) else [-a for a in v[m:]])
        for form in [[1] * n, [1] + [0] * (n - 1), [(-1) ** i for i in range(n)]]:
            tests.append('preserves ' + fields(a for v in form for a in (max(v, 0), max(-v, 0))))
            expected.append(all(not sum(a * b for a, b in zip(form, u, strict=True)) for u in hidden))
        lines = [f'{m} {n}', *('hear ' + fields(x) for x in rows), *tests, 'normal', 'seal', *tests, 'normal']
        args = ['witnessed'] if witnessed else []
        result = iter(run(binary, 'relation', '\n'.join(lines).encode(), *args).splitlines())
        before = None
        for sealed in (False, True):
            rank, lost, width = map(int, next(result).split())
            assert (rank, lost) == (len(basis) - len(hidden), len(hidden))
            if big and not sealed:
                assert width > 128
            for e in expected:
                ans = list(map(int, next(result).split()))
                if e is None:
                    assert ans == [0]
                elif isinstance(e, bool):
                    assert ans == [int(e)]
                else:
                    assert ans[0] > 0 and [Fraction(a, ans[0]) for a in ans[1:]] == e
            # Symmetric idempotent, kernel of the expected dimension.
            # Test against the independently found hidden directions.
            matrix = []
            for _ in range(n):
                d, *row = map(int, next(result).split())
                assert d > 0 and len(row) == n
                matrix.append([Fraction(x, d) for x in row])
            assert matrix == list(map(list, zip(*matrix, strict=True)))
            assert sum(row[i] for i, row in enumerate(matrix)) == n - lost
            assert not sealed or matrix == before
            before = matrix
            for v in [*matrix, *hidden]:
                u = [sum(x * y for x, y in zip(v, r, strict=True)) for r in matrix]
                assert u == ([0] * n if v in hidden else v)
        assert next(result, None) is None

    # Pivots in either chart, interior zero rows, fractions and both signs.
    rows = [[0, 0, 0, 1, 0], [0, 3, 2, 2, 1], [2, 1, 4, 3, 8], [9, 1, 7, 4, 6], [2, 3, 1, 4, 5]]
    for k in range(1, len(rows) + 1):
        check(3, 2, rows[:k])
        check(3, 2, rows[:k][::-1])
    stream = rows[:3] + [[a + 3 * b for a, b in zip(rows[1], rows[2])], rows[3], rows[0], rows[4], rows[4]]
    for k in range(1, len(stream) + 1):
        check(3, 2, stream[:k], witnessed=True)
        check(3, 2, stream[:k][::-1], witnessed=True)
    # Fault first or last. A second such fault can corroborate the first.
    for order in itertools.permutations([[3, 4], [1, 2], [2, 4]]):
        check(1, 1, list(order), witnessed=True)
        check(1, 1, [*order, [3, 4]], witnessed=True)
    for n in range(2, 10):
        examples = [[int(i == j) for j in range(n)] for i in range(n)]
        check(n, n, [sensor(x, 'cycle') + x for x in examples])
        check(n, n, [sensor(x, 'weighted') + x for x in examples[::-1]])
    check(
        8,
        3,
        [[((1 << 61) - i * i) * int(i == j) + i * j for j in range(8)] + [i, 8 - i, i * i] for i in range(8)],
        True,
    )
    # An input outside the integral image can be inside the rational
    # span. Do not silently narrow it to a port. Compare against the
    # exact cyclic winding in ChartRelation.compatible, including a
    # decimal cycle whose denominator occupies more than a span.
    for d, w in ((9, 1), (7, 2), (28, 2), (13, 3), (20, 10)):
        rows = [f'{d} {d}']
        for i in range(d):
            x = [int(j == i) for j in range(d)]
            y = [w * x[j] + x[(j + 1) % d] for j in range(d)]
            rows.append('hear ' + ' '.join(map(str, y + x)))
        y = [1] + [0] * (d - 1)
        rows += ['seal', 'read ' + ' '.join(map(str, y))]
        price, *v = map(int, run(binary, 'relation', '\n'.join(rows).encode()).split())
        assert price == w**d - (-1) ** d
        for i in range(d):
            total = 0
            for j in range(d):
                total = y[(i + j) % d] - w * total
            assert v[i] * (1 - (-w) ** d) == price * total

    # A repeated observation can refute an earlier unique continuation
    # without enlarging the input span. The sum is still determined.
    raw = b'''1 2
hear 4 1 3
preserves 1 0 0 0
hear 4 3 1
preserves 1 0 0 0
preserves 1 0 1 0
seal
read 9
project 4 5
'''
    assert run(binary, 'relation', raw).splitlines() == [b'1', b'0', b'1', b'1 0 9', b'1 0 9']
    # Both sections get genuine turns with identical answers. The first
    # cannot distinguish them. A question carries no evidence at all.
    rows = [b'4 2']
    for i in range(64):
        rows.append(str(i % 2 + 1).encode() + b' 0 0 0 0 0 0 0 0' + (b' 1 0' if i % 2 else b' 0 1') * 4)
    rows.extend([b'0 0 0 0 0 0 0 0 0' + b' 1 0' * 4] * 2)
    result = run(binary, 'sections', b'\n'.join(rows)).splitlines()
    assert result[-2] == result[-1] and result[-1].split()[:3] == [b'1', b'0', b'1']


def alignments(binary):
    from relation_panel import sensor, cells

    def sample(i):
        return [(i * i + 5 * j + i * i * i * j + j * j * i + 81) % (37 + 6 * j) for j in range(5)]

    def row(t):
        return sensor(sample(t), 'mirrored')

    # Calibrate from both sides of zero delay, then deliver an unseen
    # sample. No phase, paired index or name occurs in the actual input.
    for delays in ((3, -4), (-5, 0, 6), (3, 7, 0)):
        test = [f'{5} {5}']
        for k, d in enumerate(delays):
            for i in range(512 * k, 512 * (k + 1)):
                y = row(i - d) if i >= d else [0] * 5
                test.append('hear ' + cells(y + sample(i)))
            test.extend(('clock', 'read ' + cells(row(5000)), 'clock'))
        test.extend(('seal', 'read ' + cells(row(5000))))
        answers = run(binary, 'align', '\n'.join(test).encode()).splitlines()
        for k, d in enumerate(delays):
            before, release, after = answers[3 * k : 3 * k + 3]
            tick, starts, up, down, common, paid, failed, inputs, lost, local = map(int, before.split())
            assert before == after and tick == 512 * (k + 1) and up - down == d and starts == k
            assert inputs == common == 5 and paid > failed and not lost and not local
            unit, *x = map(int, release.split())
            assert unit and x == [unit * a for a in sample(5000)]
        assert list(map(int, answers[-1].split())) == [1, *sample(5000)]
    # Every tested delay makes the same promise on a constant stream.
    data = b'1 1\n' + (b'hear 11 19\n' * 256) + b'clock\nread 11\n'
    answer = run(binary, 'align', data).splitlines()
    assert answer[0].split()[4] == b'0' and answer[1] == b'0'


if __name__ == '__main__':
    program = sys.argv[1]
    audio()
    symbols(program)
    retention(program)
    conditional(program)
    partitions(program)
    cohorts(program)
    prerequisites(program)
    action_checks(program)
    panel_builders(program)
    relations(program)
    alignments(program)
    panel(program, "card" in sys.argv[2:])
    passage = bytes(range(256)) * 4 + b"abacabadabacaba" * 100
    output = run(program, "bytes", passage, "write")
    assert output == run(program, "bytes", passage, "write")
    assert len(output.splitlines()) == 8 and output.count(b" writes ") == 4
    print("transport controls passed")
