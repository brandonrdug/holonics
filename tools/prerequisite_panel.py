"""Can two completed exchanges change the next one?

    python3 tools/prerequisite_panel.py HOLARCHY NEW_DIR cube|familiar|faces|mirror|neutral
    python3 tools/prerequisite_panel.py HOLARCHY NEW_DIR [agree|differ|free|swap|fresh|gap|before]

The final exchanges contain no further example of the tested cue.
All endings use identical, blinded prompts. The actual
answer table is scored only in this program. One hearing uses one place.
"""

import itertools
import subprocess
import sys
from collections import Counter
from pathlib import Path

import crossing_panel as xp
import logic_panel as lp
import phase_panel as ph


def clause(names, cue, origin, bit):
    a, b, c = names
    assert len(set(names)) == 3
    direction = 1 if bit else -1
    return f'{a} gave the book to {b} near {c}. {names[origin]} {cue} {names[(origin + direction) % 3]}.\n'


def lesson(law):
    """Every block gets a new pair of input bits. Each determines one
    participant in an ordinary exchange. The three later contacts are
    the same cycle from three origins. The extra lines come from the
    existing school and contain none of the three cue words.
    """
    free = law == 'free'
    cells = ph.cycle(8, 2) if free else ph.cycle(4, 3)
    names = lp.POOLS['name'].split()
    half = len(names) // 2
    text = lp.relations(20 * 128).splitlines(keepends=True)
    counts = Counter()
    for epoch, cell in enumerate(cells * 2):
        if free:
            x, y, z = cell // 4, cell // 2 % 2, cell % 2
        else:
            x, y = divmod(cell, 2)
            z = (x == y) ^ (law == 'differ')
        counts[x, y, z] += 1
        meetings = [('hailed', 0, x), ('invited', 0, y), *(('called', j, z) for j in range(3))]
        for k, (cue, origin, bit) in enumerate(meetings):
            i = 5 * epoch + k
            turn, start = divmod(11 * i + i // 4, len(names))
            offsets = (0, 1 + turn % (half - 1), half + turn % half)
            people = [names[(start + d) % len(names)] for d in offsets]
            text[4 * i] = clause(people, cue, origin, bit)
    assert len(counts) == (8 if free else 4) and len(set(counts.values())) == 1
    return ''.join(text)


def ending(law, x, y):
    a, b = ['Emma', 'Noah', 'Ruby'], ['Hugo', 'Liam', 'Iris']
    if law == 'fresh':
        a, b = ['Sena', 'Pavo', 'Rilo'], ['Kira', 'Malu', 'Zeno']
        assert set(a + b).isdisjoint(lp.POOLS['name'].split())
    first, second = clause(a, 'hailed', 0, x), clause(b, 'invited', 0, y)
    if law == 'before':
        return ''
    if law == 'swap':
        return second + first
    if law == 'gap':
        filler = lp.relations(32).splitlines(keepends=True)
        return first + ''.join(filler[1::4]) + second + ''.join(filler[3::4])
    return first + second


def questions():
    forward, backward = (xp.directed_data(reverse)[1] for reverse in (False, True))
    out = []
    for (k, p, a), (j, r, b) in zip(forward, backward, strict=True):
        assert (k, p) == (j, r)
        if a != b:
            assert len(a) == len(b) == 4
            out.append((k, p, a, b))
    assert len(out) == len({p for _, p, _, _ in out}) == 96
    return out


def ask(binary, folder, options, case, train, blind, qs, direction):
    out = folder / (case + '.tsv')
    err = out.with_suffix('.err')
    model = [
        'places=1',
        'cores=1',
        'forks=1',
        'bound',
        'earned=field',
        'priced',
        'extend-cut',
        'remember',
        'anchor=reciprocal',
        'interval',
        'prices',
        'trace=step1:0,step2:0,step3:0',
        *options,
    ]
    with out.open('xb') as tsv, err.open('xb') as log:
        subprocess.run(
            [binary, 'panel', train, str(train.stat().st_size), '2', blind, *model], stdout=tsv, stderr=log, check=True
        )
    with out.open(encoding='utf-8', errors='replace', newline='\n') as f:
        rows = [line.rstrip('\n').split('\t') for line in f]
    if len(rows) != len(qs) + 2 or 'seconds: wall=' not in err.read_text():
        raise ValueError('incomplete panel')
    result = []
    for (k, p, a, b), (j, r, w, y) in zip(qs, rows[: len(qs)], strict=True):
        if (k, p, '????') != (j, r, y):
            raise ValueError(f'{k} changed prompt or response length')
        result.append(lp.ends_there(lp.unescaped(w), a if direction else b))
    return result


def blinded(folder, qs):
    blind = folder / 'blind.tsv'
    with blind.open('x', encoding='utf-8') as f:
        for k, p, _, _ in qs:
            print(k, p, '????', sep='\t', file=f)
        print('world:0', 'These words ', 'were here.', sep='\t', file=f)
        print('prose:0', 'The owl ', '.............', sep='\t', file=f)
    return blind


def routes(pilot, mask):
    """A pair of square boundaries. Two configurations of the three
    earlier exchanges are completely absent, in both directions.
    """
    v = 1 << pilot
    assert not v & mask
    rows = [x ^ mask for j in range(3) if j != pilot for x in (0, v, v | (1 << j), 1 << j)]
    missing = sorted(set(range(8)) - set(rows))
    assert len(missing) == 2 and missing[0] ^ missing[1] == v
    assert all((x ^ y).bit_count() == 1 for x, y in zip(rows, rows[1:] + rows[:1], strict=True))
    return rows * 16, missing


def advances(x, law):
    if law == 'neutral':
        x &= 3
    return (x.bit_count() % 2 == 0) ^ (law == 'mirror')


def three_cues(values, law):
    names = lp.POOLS['name'].split()
    half = len(names) // 2
    lines = lp.relations(16 * len(values)).splitlines(keepends=True)
    for t, x in enumerate(values):
        for h, cue in enumerate(('hailed', 'invited', 'thanked' if law == 'familiar' else 'saluted', 'called')):
            i = 4 * t + h
            turn, start = divmod(11 * i + i // 4, len(names))
            offsets = (0, 1 + turn % (half - 1), half + turn % half)
            people = [names[(start + j) % len(names)] for j in offsets]
            bit = (x >> h) & 1 if h < 3 else advances(x, law)
            lines[4 * i] = clause(people, cue, 0, bit)
    return ''.join(lines)


def terminal(x, law):
    names = ('Emma Noah Ruby', 'Hugo Liam Iris', 'Lucy Paul Finn')
    if law == 'mirror':
        names = ('Sena Pavo Rilo', 'Kira Malu Zeno', 'Dara Wila Runo')
        assert set(' '.join(names).split()).isdisjoint(lp.POOLS['name'].split())
    last = [
        clause(names[i].split(), cue, 0, (x >> i) & 1)
        for i, cue in enumerate(('hailed', 'invited', 'thanked' if law == 'familiar' else 'saluted'))
    ]
    return ''.join(reversed(last) if law == 'mirror' else last)


def corners(binary, folder, law):
    folder.mkdir(parents=True, exist_ok=False)
    qs = [item for item in questions() if item[0].startswith('step1:')]
    blind = blinded(folder, qs)
    methods = {'pairs': 'prior', 'field': 'prior=field', 'events': 'prior=events', 'actions': 'prior=actions'}
    if law in ('mirror', 'neutral'):
        methods = {'actions': 'prior=actions'}
    if law in ('cube', 'familiar'):
        splits = [('all', ph.cycle(8, 2) * 2, list(range(8)))]
    else:
        splits = [
            (f'{pilot}-{mask}', *routes(pilot, mask))
            for pilot in range(3)
            for mask in range(8)
            if not mask & (1 << pilot)
        ]
    total = Counter()
    both = Counter()
    for key, values, held in splits:
        if law not in ('cube', 'familiar'):
            assert set(held).isdisjoint(values)
        history = three_cues(values, law)
        assert all(p not in history for _, p, _, _ in qs)
        results = {m: [] for m in methods}
        for x in held:
            d = folder / key / str(x)
            d.mkdir(parents=True)
            train = d / 'train'
            train.write_text(history + terminal(x, law), encoding='utf-8')
            direction = advances(x, law)
            with (d / 'key.tsv').open('x', encoding='utf-8') as f:
                for k, p, a, b in qs:
                    print(k, p, a if direction else b, sep='\t', file=f)
            for m, method in methods.items():
                hits = ask(binary, d, ['nearest', method], m, train, blind, qs, direction)
                results[m].append(hits)
                total[m] += sum(hits)
        for m, rows in results.items():
            joint = sum(all(r) for r in zip(*rows, strict=True))
            both[m] += joint
            print(
                law,
                key,
                m,
                'held=' + ','.join(map(str, held)),
                list(map(sum, rows)),
                f'all={joint}/{len(qs)}',
                flush=True,
            )
    n = sum(len(s) for _, _, s in splits) * len(qs)
    for m in methods:
        print(law, m, f'total={total[m]}/{n}', f'all={both[m]}/{len(splits) * len(qs)}', flush=True)


def run(binary, folder, law):
    if law in ('cube', 'familiar', 'faces', 'mirror', 'neutral'):
        corners(binary, folder, law)
        return
    folder.mkdir(parents=True, exist_ok=False)
    qs = questions()
    blind = blinded(folder, qs)
    base = lesson(law)
    methods = {
        'shadow': ['nearest', 'prior=shadow'],
        'single': ['nearest', 'prior=single'],
        'continuous': ['nearest', 'prior=continuous'],
        'overlap': ['prior'],
        'local': ['nearest', 'prior'],
    }
    if law not in ('agree', 'differ'):
        methods = {'local': methods['local']}
    results = {case: [] for case in methods}
    size = None
    for x, y in itertools.product(range(2), repeat=2):
        d = folder / f'{x}{y}'
        d.mkdir()
        train = d / 'train'
        train.write_text(base + ending(law, x, y), encoding='utf-8')
        if size is None:
            size = train.stat().st_size
        assert size == train.stat().st_size
        direction = (x == y) ^ (law == 'differ')
        with (d / 'key.tsv').open('x', encoding='utf-8') as f:
            for k, p, a, b in qs:
                print(k, p, a if direction else b, sep='\t', file=f)
        for case, options in methods.items():
            hits = ask(binary, d, options, case, train, blind, qs, direction)
            results[case].append(hits)
            print(law, x, y, case, 'bytes=' + str(size), sum(hits), len(hits), flush=True)
    for case, runs in results.items():
        all_four = sum(all(m) for m in zip(*runs, strict=True))
        print(f'{law} {case} total={sum(map(sum, runs))}/384 all-four={all_four}/96', flush=True)


LAWS = ('agree', 'differ', 'free', 'swap', 'fresh', 'gap', 'before', 'cube', 'familiar', 'faces', 'mirror', 'neutral')

if __name__ == '__main__':
    if len(sys.argv) not in (3, 4) or len(sys.argv) == 4 and sys.argv[3] not in LAWS:
        sys.exit(__doc__)
    run(Path(sys.argv[1]).resolve(), Path(sys.argv[2]), sys.argv[3] if len(sys.argv) == 4 else 'agree')
