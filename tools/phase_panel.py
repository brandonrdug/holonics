"""A finite normality control for a conditional forecast.

python3 tools/phase_panel.py build/transport [order]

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
    edges = [radix] * radix**(width-1)
    path, out = [0], []
    while path:
        v = path[-1]
        if edges[v]:
            edges[v] -= 1
            label = (edges[v] + (v % radix if rotate else 0)) % radix
            path.append((radix*v + label) % len(edges))
        else:
            out.append(path.pop() % radix)
    # For width >= 2 the low digit of the arrival vertex is the edge.
    return out[-2::-1] if width >= 2 else list(range(radix))


def check_cycle(events, width):
    for cols in ((0,), (1,), (2,), (0, 1), (0, 2), (1, 2)):
        v = [tuple(e[k] for k in cols) for e in events]
        v += v[:width-1]
        seen = Counter(tuple(v[t:t+width]) for t in range(len(events)))
        assert len(seen) == 2**(width*len(cols)) and len(set(seen.values())) == 1


def passage(width, rotate=False):
    if width < 1:
        raise ValueError('positive word width required')
    cells = cycle(4, width)
    same = [(x//2, x%2, int(x//2 == x%2)) for x in cells]
    free = [(x//4, (x//2)%2, x%2) for x in cycle(8, width, rotate)]
    other = [(a, b, 1-y) for a, b, y in reversed(same)]
    # Orthogonal exposures in one common duration.
    for seq in (same, free, other):
        check_cycle(seq, width)
    wrapped = free + free[:width-1]
    assert len({tuple(wrapped[t:t+width]) for t in range(len(free))}) == 8**width
    turns = len(free) // len(same)
    return [('together', same*(2*turns)), ('free', free*2), ('opposite', other*(2*turns))]


def predict(binary, events, columns):
    data = [str(len(columns))]
    for e in events:
        fields = ' '.join(str(e[i]) for i in columns)
        data.append('0 ' + fields)
        data.append(str(e[-1]+1) + ' ' + fields)
    p = subprocess.run([binary, 'exposure'], input='\n'.join(data)+'\n', text=True, check=True, capture_output=True)
    answers = [tuple(map(int, s.split())) for s in p.stdout.splitlines()]
    assert len(answers) == len(events)*2 and answers[::2] == answers[1::2]
    return [(p, d, yes if y else no) for (p, d, no, yes), (_, _, y) in zip(answers[::2], events, strict=True)]


def fixed(events, columns):
    """A Laplace table on the full address. Carries its counts across changes."""
    seen, hits, out = Counter(), Counter(), []
    for e in events:
        key, world = tuple(e[i] for i in columns), e[-1]
        p = max(1, (hits[key]+1)*UNIT//(seen[key]+2))
        out.append(log_bits(UNIT)-log_bits(p if world else UNIT-p))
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
            answers = out[start:start+len(rows)]
            cut = len(rows)//2
            hits = sum((p > 32768) == bool(y) for (p, d, _), (_, _, y) in zip(answers[cut:], rows[cut:], strict=True))
            den = (len(rows)-cut)*UNIT
            price = sum(b for _, _, b in answers[cut:])*1_000_000//den
            twin = sum(table[start+cut:start+len(rows)])*1_000_000//den
            depth = Counter(d for _, d, _ in answers[cut:])
            assert all(0 < p < 65536 for p, _, _ in answers)
            results.append((''.join('ab'[i] for i in cols), name, len(rows)-cut, hits, price, depth[2], twin))
            start += len(rows)
    return results


if __name__ == '__main__':
    if len(sys.argv) not in (2, 3):
        sys.exit(__doc__)
    for rotate in (False, True):
        print("Middle order", "rotated" if rotate else "fixed")
        width = int(sys.argv[2]) if len(sys.argv) > 2 else 4
        for label, name, n, hits, price, joint, twin in experiment(Path(sys.argv[1]).resolve(), width, rotate):
            print(f'{label} {name} n={n} right={hits} microbits={price} both={joint} fixed_table={twin}')
