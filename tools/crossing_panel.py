"""Add held continuations and relation probes to an existing writing gauge.

    python3 tools/crossing_panel.py extend GAUGE WORLD WEB OUT
    python3 tools/crossing_panel.py contrasts
    python3 tools/crossing_panel.py transfer
    python3 tools/crossing_panel.py pairs OUTPUT.tsv
    python3 tools/crossing_panel.py transfer OUTPUT.tsv
    python3 tools/crossing_panel.py longer OUTPUT.tsv [...]
    python3 tools/crossing_panel.py audit OUT WORLD
    python3 tools/crossing_panel.py overlap WORLD
    python3 tools/crossing_panel.py school DIR [LINES]
    python3 tools/crossing_panel.py checkpoints HOLARCHY DIR [interval|addresses|roles|counts]
    python3 tools/crossing_panel.py directions DIR [reverse]
    python3 tools/crossing_panel.py replay HOLARCHY DIR
    python3 tools/crossing_panel.py scores AUDIT PANEL.err
    python3 tools/crossing_panel.py matrix AUDIT PANEL.err [...]
    python3 tools/crossing_panel.py paired AUDIT BEFORE.err AFTER.err
    python3 tools/crossing_panel.py escape AUDIT PANEL.err [...]

The first input is a three-field panel for holarchy. The extended panel
retains those rows in place. Use gauge=prose,world,fresh. The audit is
a separate receipt. The learner neither sees nor selects the audit set.
Matrix and paired expect .tsv writes and .err diagnostics with the same
stem. Paired requires the "prices" flag on both runs.
"""

import itertools
import re
import subprocess
import sys
from pathlib import Path

import logic_panel as lp


def bridges():
    """Move both names, prepend a clause, or insert an unrelated exchange.
    The names have matched lengths. Both directions are asked. No answer
    can be inferred from the length, the number of rows or the last name.
    """
    subjects = ('Davo', 'Leni', 'Fara', 'Tovi', 'Rima', 'Bela', 'Suli', 'Garo', 'Nelu', 'Wavo', 'Pira', 'Mero')
    pairs = list(itertools.combinations(subjects, 2))
    prefixes = ('Earlier today ', 'At the station, ', 'During the break ', 'Yesterday ')
    verbs = ('gave', 'sent', 'handed', 'lent')
    second = ('called', 'hugged', 'thanked', 'greeted')
    for j in range(64):
        a, b = pairs[j]
        k = (j // 4 + j) % len(verbs)
        for i, (first, last) in enumerate(((a, b), (b, a))):
            s = f'{first} {verbs[k]} the book to {last}. '
            q = f'{last} {second[j % len(second)]} '
            for kind, text in (
                ('direct', s + q),
                ('fronted', prefixes[j % len(prefixes)] + s + q),
                ('intervening', s + 'Pevo gave the hat to Zila. ' + q),
            ):
                yield f'{kind}:{2 * j + i}', text, first


def contrasts():
    """Paired interventions. Each name occupies each position equally often."""
    names = (
        'Davo',
        'Leni',
        'Fara',
        'Tovi',
        'Rima',
        'Bela',
        'Suli',
        'Garo',
        'Nelu',
        'Wavo',
        'Pira',
        'Mero',
        'Havi',
        'Zira',
        'Kova',
        'Vena',
    )
    for j in range(64):
        jump = 2 * (j // len(names)) + 1
        a, b, c, d = [names[(j + k * jump) % len(names)] for k in range(4)]
        v = ('gave', 'sent', 'handed', 'lent')[(j + jump) % 4]
        u = ('called', 'hugged', 'thanked', 'greeted')[(j // 4 + jump) % 4]
        start = f'{a} {v} the book to {b}. {c} {v} the book to {d}. '
        pair = f'{a} {v} the key to {b}. '
        for i in (0, 1):
            # The query chooses the earlier or later exchange.
            who, other, answer = (b, d, a) if not i else (d, b, c)
            yield f'cue:{2 * j + i}', start + f'{who} {u} ', answer
            # The final question stays byte-identical. Swap the recipients.
            body = f'{a} {v} the map to {who}. {c} {v} the map to {other}. '
            yield f'rewire:{2 * j + i}', body + f'{b} {u} ', answer
            # Change which endpoint initiates the second contact.
            left, right = (b, a) if not i else (a, b)
            yield f'either:{2 * j + i}', pair + f'{left} {u} ', right


def transfer():
    """New spellings, changed opening, different construction or later cue.
    Reuse the exact same pairs of endpoints across the four conditions.
    """
    names = (
        'Nevra',
        'Nevrin',
        'Palu',
        'Paludin',
        'Bir',
        'Biravel',
        'Yara',
        'Yaritha',
        'Sov',
        'Sovelin',
        'Trin',
        'Trilva',
        'Kaim',
        'Kairith',
        'Zylo',
        'Zylonas',
    )
    for i in range(32):
        j, reverse = divmod(i, 2)
        a, b = names[j], names[j ^ (1 if not reverse else 3)]
        v = ('gave', 'sent', 'handed', 'lent')[i % 4]
        u = ('called', 'hugged', 'thanked', 'greeted')[(i // 4 + i) % 4]
        other = ('delivered', 'carried', 'brought', 'passed')[i % 4]
        fact = f'{a} {v} the key to {b}. '
        for k, (left, right) in enumerate(((b, a), (a, b))):
            end = f'{left} {u} '
            for kind, text in (
                ('spellings', fact + end),
                ('combined', 'At dusk, ' + fact + 'Navo gave the key to Peli. ' + end),
                ('wording', f'{a} {other} the key to {b}. ' + end),
                ('delay', fact + f'{left} later {u} '),
            ):
                yield f'{kind}:{2 * i + k}', text, right


def pair_scores(path, cases=contrasts):
    """Count a pair as successful only if both changed answers match."""
    with Path(path).open(encoding='utf-8', errors='replace', newline='\n') as f:
        rows = [line.rstrip('\n').split('\t') for line in f]
    found = {k: (p, w, y) for k, p, w, y in rows}
    if len(found) != len(rows):
        raise ValueError('repeated question label')
    records = {}
    for key, p, target in cases():
        if key not in found or (found[key][0], found[key][2]) != (p, target):
            raise ValueError(f'question missing or changed on {key}')
        kind = key.split(':')[0]
        records.setdefault(kind, []).append(lp.ends_there(lp.unescaped(found[key][1]), target))
    for kind, values in records.items():
        left, right = values[::2], values[1::2]
        both = sum(a and b for a, b in zip(left, right, strict=True))
        yield kind, both, len(left), sum(left), sum(right)


def pairs(path, cases=contrasts):
    for kind, both, n, left, right in pair_scores(path, cases):
        print(f'{kind} both={both}/{n} first={left} second={right}')


def longer(files):
    """Secondary diagnostic on the original two-word completions."""
    for path in files:
        with Path(path).open(encoding='utf-8', errors='replace', newline='\n') as f:
            rows = [line.rstrip('\n').split('\t') for line in f if line.startswith('far:')]
        if not rows:
            raise ValueError('no longer completions')
        unique = {}
        for _, p, w, y in rows:
            if len(y.split()) != 2 or unique.setdefault((p, y), w) != w:
                raise ValueError('expected two words and consistent repeats')

        def score(w, y):
            x = lp.unescaped(w)
            first, second = y.split()
            parts = x.split(maxsplit=1)
            return (lp.ends_there(x, y), lp.ends_there(x, first), len(parts) == 2 and lp.ends_there(parts[1], second))

        for kind, batch in [
            ('all', [(w, y) for _, _, w, y in rows]),
            ('unique', [(w, y) for (_, y), w in unique.items()]),
        ]:
            exact, first, second = map(sum, zip(*(score(w, y) for w, y in batch)))
            print(f'{Path(path).stem} {kind} n={len(batch)} exact={exact} first={first} second={second}')


def extend(gauge, web, offset=64 << 20):
    with open(web, 'rb') as f:
        f.seek(offset)
        text = f.read(2 << 20).decode('utf-8', 'replace')
    rows = lp.starts(text, 96, 600)
    if len(rows) != 96:
        raise ValueError('need 96 starts at this offset')
    out = Path(gauge).read_bytes().rstrip(b'\n') + b'\n'
    for i, (_, p, w) in enumerate(rows):
        out += f'fresh:{i}\t{p}\t{w}\n'.encode()
    return out + b''.join(('\t'.join(t) + '\n').encode() for t in bridges())


def audit(panel, world):
    items = []
    for line in Path(panel).read_bytes().split(b'\n'):
        if line.startswith((b'world:', b'fresh:')):
            label, _, text = line.decode().split('\t')
            items.append((label, lp.unescaped(text).encode()))
    lengths = lp.copied([w for _, w in items], str(world))
    for (label, data), n in zip(items, lengths, strict=True):
        print(label, n, len(data), sep='\t')


def overlap(world):
    """Longest matching run in each constructed prompt with its reference."""
    rows = list(itertools.chain(bridges(), contrasts(), transfer()))
    samples = [(p + y).encode() for _, p, y in rows]
    lengths = lp.copied(samples, world)
    groups = {}
    for (key, p, _), data, n in zip(rows, samples, lengths, strict=True):
        groups.setdefault(key.split(':')[0], []).append((n, len(data), len(p.encode())))
    for kind, group in groups.items():
        print(
            f'{kind} n={len(group)} longest={max(k for k, _, _ in group)} '
            f'complete={sum(k == n for k, n, _ in group)} as_long_as_prompt={sum(k >= m for k, _, m in group)}'
        )


def directed_data(reverse=False):
    """Three active roles. The cue 'hailed' occurs only from the second
    participant to the first. 'called' rotates through all three. The
    reverse control changes only the destinations of this latter cue.
    """
    names = lp.POOLS['name'].split()
    n = len(names)
    lines = lp.relations(8192).splitlines(keepends=True)
    direction = -1 if reverse else 1
    for i in range(2048):
        j = 11 * i + i // 4
        k = j // n
        a, b, c = [names[(j + d) % n] for d in (0, 1 + k % (n // 2 - 1), n // 2 + k % (n // 2))]
        assert len({a, b, c}) == 3
        u = (a, b, c)
        h = i % 4
        who, target = (b, a) if not h else (u[h - 1], u[(h - 1 + direction) % 3])
        cue = 'hailed' if not h else 'called'
        lines[4 * i] = f'{a} gave the book to {b} near {c}. {who} {cue} {target}.\n'

    other = 'Davo Leni Fara Tovi Rima Bela Suli Garo Nelu Wavo Pira Mero Havi Zira Kova Vena'.split()
    assert set(other).isdisjoint(names)
    questions = []
    for i in range(32):
        u = [other[(i + j) % len(other)] for j in (0, 1 + 2 * (i // 16), 7 + 2 * (i // 16))]
        a, b, c = u
        head = f'{a} gave the book to {b} near {c}. '
        questions += [(f'known:{i}', head + f'{b} hailed ', a), (f'opposite:{i}', head + f'{a} hailed ', b)]
        questions.extend((f'step{j + 1}:{i}', head + f'{x} called ', u[(j + direction) % 3]) for j, x in enumerate(u))
    return ''.join(lines), questions


def directions(folder, reverse=False):
    out = Path(folder)
    out.mkdir(parents=True, exist_ok=False)
    data, questions = directed_data(reverse)
    (out / 'train').write_text(data, encoding='utf-8')
    with (out / 'panel.tsv').open('x', encoding='utf-8') as f:
        for row in questions:
            print(*row, sep='\t', file=f)
        print('world:0', 'The story began with ', 'a book.', sep='\t', file=f)
        print('prose:0', 'The book ', '..........', sep='\t', file=f)
    print(f'bytes={len(data.encode())} questions={len(questions)}')


def replay(binary, folder):
    """Run the two direction tests in fresh processes. Leave all writes."""
    out = Path(folder)
    out.mkdir(parents=True, exist_ok=False)
    laws = {}
    for reverse in (False, True):
        world = 'reverse' if reverse else 'forward'
        dest = out / world
        directions(dest, reverse)
        data = dest / 'train'
        for rule in ('directed', 'pooled', 'reciprocal'):
            tsv = dest / f'{rule}.tsv'
            options = [
                'cores=1',
                'places=1',
                'bound',
                'forks=2',
                'prices',
                'earned=field',
                'priced',
                'extend-cut',
                'interval',
                'anchor=' + rule,
            ]
            with tsv.open('xb') as answers, (dest / f'{rule}.err').open('xb') as log:
                subprocess.run(
                    [binary, 'panel', data, str(data.stat().st_size), '2', dest / 'panel.tsv', *options],
                    check=True,
                    stdout=answers,
                    stderr=log,
                )
            with tsv.open(encoding='utf-8', errors='replace', newline='\n') as f:
                rows = [line.rstrip('\n').split('\t') for line in f]
            expected = directed_data(reverse)[1]
            if [(k, p, y) for k, p, _, y in rows[: len(expected)]] != expected:
                raise ValueError('incomplete or changed questions')
            results = dict(lp.read(rows))
            ordinary = results['known']['exact']
            other = results['opposite']['exact']
            cycle = sum(results[f'step{i}']['exact'] for i in range(1, 4))
            print(
                f'{world} {rule} seen={ordinary}/32 opposite={other}/32 cycle={cycle}/96 '
                f'total={ordinary + other + cycle}/160',
                flush=True,
            )
            if rule == 'reciprocal':
                laws[world] = rows[: len(expected)]
    changed = both = 0
    for p, q in zip(laws['forward'], laws['reverse'], strict=True):
        if p[:2] != q[:2]:
            raise ValueError('the two hearings did not use identical prompts')
        if p[3] != q[3]:
            changed += 1
            both += all(lp.ends_there(lp.unescaped(a[2]), a[3]) for a in (p, q))
    print(f'correct in both directions on changed targets={both}/{changed}')


def school(folder, lines=8192):
    """No corpus needed. All alternative training streams have identical length."""
    data = lp.relations(int(lines)).encode()
    if not data or b'~' in data:
        raise ValueError('need relation lines and one unused mark')
    out = Path(folder)
    out.mkdir(parents=True, exist_ok=False)
    (out / 'relations').write_bytes(data)
    (out / 'spaces').write_bytes(data.replace(b'\n', b' '))
    renamed = data.replace(b'\n', b'~')
    (out / 'renamed').write_bytes(renamed)
    # One of the new marks also occurs inside an ordinary spelling.
    i = renamed.find(b' gave ', 140000)
    if i != -1:
        (out / 'interior').write_bytes(renamed[: i + 2] + b'~' + renamed[i + 3 :])
    with (out / 'panel.tsv').open('x', encoding='utf-8') as stream:
        for row in itertools.chain(bridges(), contrasts(), transfer()):
            print(*row, sep='\t', file=stream)
        print('world:0', 'The owl chased the fox. The fox ran from the ', 'owl.', sep='\t', file=stream)
        print('prose:0', 'The owl ', '...' * 32, sep='\t', file=stream)
    print(f'bytes={len(data)}')


def checkpoints(binary, folder, law='roles'):
    """Hear each prefix from scratch, retaining the full panel and physical flows."""
    options = {
        'interval': [],
        'addresses': ['remember=addresses'],
        'roles': ['remember'],
        'counts': ['remember=counts'],
    }
    base = Path(folder)
    if not (base / 'relations').exists():
        school(base)
    data = base / 'relations'
    n = data.stat().st_size
    dest = base / law
    flags = [
        'places=1',
        'cores=1',
        'forks=2',
        'bound',
        'anchor=reciprocal',
        'earned=field',
        'extend-cut',
        'priced',
        'prices',
        'gauge=prose,world,cue,rewire,either',
        'interval',
        *options[law],
    ]
    dest.mkdir(exist_ok=False)
    previous = None
    for size in [p + d for p in (65536, 131072, 262144) for d in (-1, 0, 1) if p + d < n] + [n]:
        tsv = dest / f'{size}.tsv'
        err = dest / f'{size}.err'
        with tsv.open('xb') as answers, err.open('xb') as log:
            subprocess.run(
                [binary, 'panel', data, str(size), '2', base / 'panel.tsv', *flags],
                check=True,
                stdout=answers,
                stderr=log,
            )
        report = err.read_text()
        counts = re.search(r'^binder .* units=(\d+) edges=(\d+)', report, re.M)
        if not counts:
            raise ValueError('missing register counts')
        _, all_flows = prices(err, raw=True)
        flows = {k: q for k, q in all_flows.items() if k.split(':')[0] in ('cue', 'rewire', 'either')}
        kinds = []
        for kind, both, total, _, _ in pair_scores(tsv):
            cost = re.search(rf'^gauge kind={kind} rows={2 * total} .*own going-on=(\d+) of (\d+)', report, re.M)
            if not cost or sum(len(flows[f'{kind}:{i}']) for i in range(2 * total)) != int(cost[2]):
                raise ValueError(f'missing prices for {kind}')
            kinds.append(f'{kind}={both}/{total}@{cost[1]}')
        same = '-' if previous is None else sum(q == previous[k] for k, q in flows.items())
        print(law, size, f'units={counts[1]} edges={counts[2]}', *kinds, f'same-flows={same}', flush=True)
        previous = flows


def screened(receipt, text):
    """Earlier diagnostics give only the truncated millibits for each row."""
    keep = {}
    for row in Path(receipt).read_text().splitlines():
        key, length, size = row.split()
        if key.startswith('fresh:') and int(length) < 64:
            keep[key] = int(size)
    pattern = (
        r"gauge row=(fresh:\d+) .*the world's going-on=(\d+) of (\d+), "
        r"zero-flow=\d+ world-zero=(\d+) raster-octets=(\d+)(?: world-price=(\d+))?"
    )
    found = re.findall(pattern, text)
    rows = {k: tuple(int(x) if x else None for x in fields) for k, *fields in found}
    if len(found) != len(rows) or not keep or any(k not in rows or rows[k][1] != n for k, n in keep.items()):
        raise ValueError('incomplete, duplicate or mismatched gauge rows')
    n = sum(keep.values())
    if all(rows[k][4] is not None for k in keep):
        cost = 1000 * sum(rows[k][4] for k in keep) // (n << 16)
    else:
        cost = sum(rows[k][0] * rows[k][1] for k in keep) // n
    return dict(
        rows=len(keep),
        octets=n,
        millibits=cost,
        zero=sum(rows[k][2] for k in keep),
        raster=sum(rows[k][3] for k in keep),
    )


def matrix(receipt, files):
    """One row per complete joint hearing. No default zero for an unasked test."""
    template = None
    for raw in files:
        path = Path(raw)
        text = path.read_text()
        with path.with_suffix('.tsv').open(encoding='utf-8', errors='replace', newline='\n') as f:
            rows = [line.rstrip('\n').split('\t') for line in f]
        labels = [(k, p, y) for k, p, _, y in rows]
        if template is None:
            template = labels
        if labels != template or len({k for k, p, y in labels}) != len(labels):
            raise ValueError('inconsistent panel or repeated question label')
        stats = dict(lp.read(rows))

        def get(pattern):
            answers = re.findall(pattern, text, re.M)
            if len(answers) != 1:
                raise ValueError(f'{path} expected one match for {pattern}')
            return int(answers[0])

        g = screened(receipt, text)
        free = sum(
            get(rf'^gauge kind={a} rows={n} .*raster-octets=(\d+)')
            for a, n in [('prose', 4), ('world', 36), ('fresh', 96)]
        )
        if not re.search('^seconds: wall=', text, re.M) or 'RUN_STOPPED' in text:
            raise ValueError('incomplete hearing')
        parts = ['seen+', 'unseen+', 'seen-', 'unseen-']
        if any(stats[k]['rows'] != 200 for k in parts):
            raise ValueError('incomplete arithmetic panel')
        scores = dict(
            written=get(r'^names shown asked=500 right=(\d+)'),
            spoken=get(r'^names shown2 asked=500 right=(\d+)'),
            judged=get(r'judged as asked=(\d+)/320'),
            starts=get(r'name alone=(\d+)/320'),
            original=get(r"^gauge kind=world .*own going-on=(\d+) of 21698"),
            original_zero=get(r'^gauge kind=world .*world-zero=(\d+)'),
            screened=g['millibits'],
            screened_zero=g['zero'],
            pixels=free,
            arithmetic=sum(stats[k]['exact'] for k in parts),
            closed=stats['open']['closed'],
            broke=stats['open']['broke'],
        )
        for k in (
            'word',
            'bind',
            'xfresh',
            'xbind2',
            'xbind3',
            'xfname',
            'xname2',
            'direct',
            'fronted',
            'intervening',
            'far',
        ):
            if k in stats:
                scores[k] = stats[k]['exact']
        for cases in (contrasts, transfer):
            if next(cases())[0].split(':')[0] in stats:
                for k, both, _, _, _ in pair_scores(path.with_suffix('.tsv'), cases):
                    scores[k + '_pairs'] = both
        if raw == files[0]:
            print('hearing', *scores, sep='\t')
        print(path.stem, *scores.values(), sep='\t')


def prices(name, raw=False):
    """Recompute every charge from the unsmoothed physical flows."""
    from gesture_panel import log_bits

    text = Path(name).read_text()
    meter = re.findall(r"^gauge row=(\S+) .*world-price=(\d+)", text, re.M)
    ledger = {k: int(v) for k, v in meter}
    result = {}
    for row in text.splitlines():
        if not row.startswith('gauge flows='):
            continue
        k, *fields = row[len('gauge flows=') :].split()
        values = tuple(map(int, fields))
        if k in result or not values or not all(0 <= n <= 1 << 32 for n in values):
            raise ValueError(f'invalid reference flows on {k}')
        costs = tuple(33 << 16 if not n else 0 if n == 1 << 32 else (32 << 16) - log_bits(n) for n in values)
        if sum(costs) != ledger[k]:
            raise ValueError(f'flow and cost disagree on {k}')
        result[k] = values if raw else costs
    with Path(name).with_suffix('.tsv').open('rb') as f:
        inputs = [(k, p, y) for k, p, _, y in (row.rstrip(b'\n').split(b'\t') for row in f)]
    return inputs, result


def paired(receipt, before, after):
    prompts, u = prices(before)
    other, v = prices(after)
    if prompts != other:
        raise ValueError('different prompts or references')
    for kind in ('world', 'fresh'):
        rows = []
        for line in Path(receipt).read_text().splitlines():
            key, span, size = line.split()
            if not key.startswith(kind + ':') or (kind == 'fresh' and int(span) >= 64):
                continue
            if len(u[key]) != int(size) or len(v[key]) != int(size):
                raise ValueError(f'wrong reference length on {key}')
            rows.extend(zip(u[key], v[key], strict=True))
        if not rows:
            raise ValueError(f'no paired observations of {kind}')
        zero = 33 << 16
        for phase, subset in (
            ('all', rows),
            ('both', [(a, b) for a, b in rows if max(a, b) < zero]),
            ('opened', [(a, b) for a, b in rows if a == zero and b < zero]),
            ('lost', [(a, b) for a, b in rows if a < zero and b == zero]),
            ('neither', [(a, b) for a, b in rows if a == b == zero]),
        ):
            n = len(subset)
            if not n:
                print(kind, phase, 'n=0')
                continue
            x, y = (1000 * sum(c) // (n << 16) for c in zip(*subset))
            gain = sum(a > b for a, b in subset)
            loss = sum(a < b for a, b in subset)
            print(f'{kind} {phase} n={n} before={x} after={y} cheaper={gain} dearer={loss}')


def escape(receipt, files):
    """A normalised octet model even on the holes in the original wave.

    Price the mixture of (1-2^-k) of the wave and 2^-k uniform over
    all octets. Also report the best fixed k with the benefit of hindsight.
    """
    from collections import Counter
    from gesture_panel import log_bits

    keep = {
        row.split()[0]
        for row in Path(receipt).read_text().splitlines()
        if row.startswith('fresh:') and int(row.split()[1]) < 64
    }
    if not keep:
        raise ValueError('no screened references')
    previous = None
    for path in files:
        inputs, costs = prices(path, raw=True)
        if previous is not None and previous != inputs:
            raise ValueError('different panels')
        previous = inputs
        counts = Counter(f for key in keep for f in costs[key])
        table = []
        for k in range(33):
            total = 0
            for f, n in counts.items():
                num = ((1 << k) - 1) * f + (1 << 24)
                shift = max(0, num.bit_length() - 32)
                total += n * (((32 + k - shift) << 16) - log_bits(num >> shift))
            table.append(1000 * total // (sum(counts.values()) << 16))
        best = min(range(len(table)), key=table.__getitem__)
        print(
            Path(path).stem,
            f'n={sum(counts.values())}',
            *(f'k{k}={table[k]}' for k in (0, 1, 3, 8, 16, 24)),
            f'hindsight_k={best} best={table[best]}',
        )


if __name__ == '__main__':
    args = sys.argv[1:]
    if len(args) == 5 and args[0] == 'extend':
        _, gauge, world, web, out = args
        with open(out, 'xb') as f:
            f.write(extend(gauge, web))
        audit(out, world)
    elif args == ['contrasts']:
        for row in contrasts():
            print(*row, sep='\t')
    elif len(args) == 2 and args[0] == 'pairs':
        pairs(args[1])
    elif args == ['transfer']:
        for row in transfer():
            print(*row, sep='\t')
    elif len(args) == 2 and args[0] == 'transfer':
        pairs(args[1], transfer)
    elif len(args) >= 2 and args[0] == 'longer':
        longer(args[1:])
    elif len(args) == 3 and args[0] == 'audit':
        audit(args[1], args[2])
    elif len(args) == 2 and args[0] == 'overlap':
        overlap(args[1])
    elif len(args) in (2, 3) and args[0] == 'directions' and args[2:] in ([], ['reverse']):
        directions(args[1], bool(args[2:]))
    elif len(args) == 3 and args[0] == 'replay':
        replay(Path(args[1]).resolve(), args[2])
    elif len(args) in (2, 3) and args[0] == 'school':
        school(*args[1:])
    elif len(args) in (3, 4) and args[0] == 'checkpoints':
        checkpoints(Path(args[1]).resolve(), *args[2:])
    elif len(args) == 3 and args[0] == 'scores':
        g = screened(args[1], Path(args[2]).read_text())
        print('screened', *(f'{k}={v}' for k, v in g.items()))
    elif len(args) >= 3 and args[0] == 'matrix':
        matrix(args[1], args[2:])
    elif len(args) == 4 and args[0] == 'paired':
        paired(*args[1:])
    elif len(args) >= 3 and args[0] == 'escape':
        escape(args[1], args[2:])
    else:
        sys.exit(__doc__)
