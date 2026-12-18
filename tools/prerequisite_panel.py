"""Can two completed exchanges change the next one?

    python3 tools/prerequisite_panel.py HOLARCHY NEW_DIR [agree|differ|free|swap|fresh|gap|before]

Each hearing ends with two exchanges and no further example of the tested
cue. All four final combinations use identical, blinded prompts. The actual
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


def run(binary, folder, law):
    folder.mkdir(parents=True, exist_ok=False)
    qs = questions()
    blind = folder / 'blind.tsv'
    with blind.open('x', encoding='utf-8') as f:
        for k, p, _, _ in qs:
            print(k, p, '????', sep='\t', file=f)
        print('world:0', 'These words ', 'were here.', sep='\t', file=f)
        print('prose:0', 'The owl ', '.............', sep='\t', file=f)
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


LAWS = ('agree', 'differ', 'free', 'swap', 'fresh', 'gap', 'before')

if __name__ == '__main__':
    if len(sys.argv) not in (3, 4) or len(sys.argv) == 4 and sys.argv[3] not in LAWS:
        sys.exit(__doc__)
    run(Path(sys.argv[1]).resolve(), Path(sys.argv[2]), sys.argv[3] if len(sys.argv) == 4 else 'agree')
