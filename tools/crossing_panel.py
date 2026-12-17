"""Add held continuations and relation probes to an existing writing gauge.

    python3 tools/crossing_panel.py extend GAUGE WORLD WEB OUT
    python3 tools/crossing_panel.py audit OUT WORLD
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
        k = (j//4 + j) % len(verbs)
        for i, (first, last) in enumerate(((a, b), (b, a))):
            s = f'{first} {verbs[k]} the book to {last}. '
            q = f'{last} {second[j % len(second)]} '
            for kind, text in (
                ('direct', s+q), ('fronted', prefixes[j % len(prefixes)]+s+q),
                ('intervening', s+'Pevo gave the hat to Zila. '+q)
            ):
                yield f'{kind}:{2*j+i}', text, first


def extend(gauge, web, offset=64 << 20):
    with open(web, 'rb') as f:
        f.seek(offset)
        text = f.read(2 << 20).decode('utf-8', 'replace')
    rows = lp.starts(text, 96, 600)
    if len(rows) != 96:
        raise ValueError('need 96 starts at this offset')
    out = Path(gauge).read_bytes().rstrip(b'\n')+b'\n'
    for i, (_, p, w) in enumerate(rows):
        out += f'fresh:{i}\t{p}\t{w}\n'.encode()
    return out + b''.join(('\t'.join(t)+'\n').encode() for t in bridges())


def audit(panel, world):
    items = []
    for line in Path(panel).read_bytes().split(b'\n'):
        if line.startswith((b'world:', b'fresh:')):
            label, _, text = line.decode().split('\t')
            items.append((label, lp.unescaped(text).encode()))
    lengths = lp.copied([w for _, w in items], str(world))
    for (label, data), n in zip(items, lengths, strict=True):
        print(label, n, len(data), sep='\t')


def screened(receipt, text):
    """Earlier diagnostics give only the truncated millibits for each row."""
    keep = {}
    for row in Path(receipt).read_text().splitlines():
        key, length, size = row.split()
        if key.startswith('fresh:') and int(length) < 64:
            keep[key] = int(size)
    pattern = (r"gauge row=(fresh:\d+) .*the world's going-on=(\d+) of (\d+), "
               r"zero-flow=\d+ world-zero=(\d+) raster-octets=(\d+)(?: world-price=(\d+))?")
    found = re.findall(pattern, text)
    rows = {k: tuple(int(x) if x else None for x in fields) for k, *fields in found}
    if len(found) != len(rows) or not keep or any(k not in rows or rows[k][1] != n for k, n in keep.items()):
        raise ValueError('incomplete, duplicate or mismatched gauge rows')
    n = sum(keep.values())
    if all(rows[k][4] is not None for k in keep):
        cost = 1000 * sum(rows[k][4] for k in keep) // (n << 16)
    else:
        cost = sum(rows[k][0]*rows[k][1] for k in keep)//n
    return dict(rows=len(keep), octets=n, millibits=cost, zero=sum(rows[k][2] for k in keep),
                raster=sum(rows[k][3] for k in keep))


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
        free = sum(get(fr'^gauge kind={a} rows={n} .*raster-octets=(\d+)')
                   for a, n in [('prose', 4), ('world', 36), ('fresh', 96)])
        if not re.search('^seconds: wall=', text, re.M) or 'RUN_STOPPED' in text:
            raise ValueError('incomplete hearing')
        parts = ['seen+', 'unseen+', 'seen-', 'unseen-']
        if any(stats[k]['rows'] != 200 for k in parts):
            raise ValueError('incomplete arithmetic panel')
        scores = dict(written=get(r'^names shown asked=500 right=(\d+)'),
                      spoken=get(r'^names shown2 asked=500 right=(\d+)'),
                      judged=get(r'judged as asked=(\d+)/320'), starts=get(r'name alone=(\d+)/320'),
                      original=get(r"^gauge kind=world .*own going-on=(\d+) of 21698"),
                      original_zero=get(r'^gauge kind=world .*world-zero=(\d+)'),
                      screened=g['millibits'], screened_zero=g['zero'], pixels=free,
                      arithmetic=sum(stats[k]['exact'] for k in parts),
                      closed=stats['open']['closed'], broke=stats['open']['broke'])
        for k in ('word', 'bind', 'xfresh', 'xbind2', 'xbind3', 'xfname', 'xname2', 'direct', 'fronted', 'intervening', 'far'):
            if k in stats:
                scores[k] = stats[k]['exact']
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
        k, *fields = row[len('gauge flows='):].split()
        values = tuple(map(int, fields))
        if k in result or not values or not all(0 <= n <= 1 << 32 for n in values):
            raise ValueError(f'invalid reference flows on {k}')
        costs = tuple(33 << 16 if not n else 0 if n == 1 << 32 else (32 << 16)-log_bits(n)
                      for n in values)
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
            if not key.startswith(kind+':') or (kind == 'fresh' and int(span) >= 64):
                continue
            if len(u[key]) != int(size) or len(v[key]) != int(size):
                raise ValueError(f'wrong reference length on {key}')
            rows.extend(zip(u[key], v[key], strict=True))
        if not rows:
            raise ValueError(f'no paired observations of {kind}')
        zero = 33 << 16
        for phase, subset in (
            ('all', rows),
            ('both', [(a,b) for a,b in rows if max(a,b) < zero]),
            ('opened', [(a,b) for a,b in rows if a == zero and b < zero]),
            ('lost', [(a,b) for a,b in rows if a < zero and b == zero]),
            ('neither', [(a,b) for a,b in rows if a == b == zero]),
        ):
            n = len(subset)
            if not n:
                print(kind, phase, 'n=0')
                continue
            x, y = (1000*sum(c)//(n << 16) for c in zip(*subset))
            gain = sum(a>b for a,b in subset)
            loss = sum(a<b for a,b in subset)
            print(f'{kind} {phase} n={n} before={x} after={y} cheaper={gain} dearer={loss}')


def escape(receipt, files):
    """A normalised octet model even on the holes in the original wave.

    Price the mixture of (1-2^-k) of the wave and 2^-k uniform over
    all octets. Also report the best fixed k with the benefit of hindsight.
    """
    from collections import Counter
    from gesture_panel import log_bits

    keep = {row.split()[0] for row in Path(receipt).read_text().splitlines()
            if row.startswith('fresh:') and int(row.split()[1]) < 64}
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
            for f,n in counts.items():
                num = ((1 << k)-1)*f + (1 << 24)
                shift = max(0,num.bit_length()-32)
                total += n*(((32+k-shift) << 16)-log_bits(num >> shift))
            table.append(1000*total//(sum(counts.values()) << 16))
        best = min(range(len(table)), key=table.__getitem__)
        print(Path(path).stem, f'n={sum(counts.values())}', *(f'k{k}={table[k]}' for k in (0,1,3,8,16,24)),
              f'hindsight_k={best} best={table[best]}')


if __name__ == '__main__':
    args = sys.argv[1:]
    if len(args) == 5 and args[0] == 'extend':
        _, gauge, world, web, out = args
        with open(out, 'xb') as f:
            f.write(extend(gauge, web))
        audit(out, world)
    elif len(args) == 3 and args[0] == 'audit':
        audit(args[1], args[2])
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
