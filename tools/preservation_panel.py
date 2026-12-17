"""Run frozen tests of what the receiver retains.

    python3 tools/preservation_panel.py build/transport [build/paths]

Each invocation hears only the training labels. Replaying the same unlabelled
questions after freeing all rejected hypotheses must give exactly the same answers.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys


def replay(binary, shape, teaching, questions, control=None):
    # A physical release separates the two readings. Packet order is the only clock.
    trials = [b'0 ' + x for x in questions]
    rows = [shape, *teaching, *trials, str(2*sys.maxsize+1).encode(), *trials]
    cmd = [binary, 'resolve'] + ([control] if control else [])
    p = subprocess.run(cmd, input=b'\n'.join(rows)+b'\n', stdout=subprocess.PIPE, check=True)
    results = p.stdout.splitlines()
    tail = results.pop().split()
    assert tail[0] == b'policy'
    policy = list(map(int, tail[1:]))
    lines = [list(map(int, r.split())) for r in results]
    cut = len(teaching)
    answers = lines[cut:cut+len(trials)]
    assert [r[:1] for r in answers] == lines[cut+len(trials):]
    return policy, answers, lines[:cut]


def fold(binary, shape, rows, task):
    mode, f, order = task
    train, unknown = [], []
    for sense, speaker, digit, path in rows:
        if not mode & (1 << sense):
            continue
        if (sense and speaker) or (not sense and speaker == f):
            unknown.append((sense, digit, path))
        else:
            train.append((sense, digit, path))
    if order == 'backward':
        train.reverse()
    if order in ('blocked', 'sight-first', 'no-change'):
        train.sort(key=lambda x: x[0], reverse=order == 'sight-first')
    classes = max(y for _, y, _ in train)+1
    teach = [str(y+1).encode()+b' '+x for _, y, x in train]
    control = {'no-change': 'stationary', 'immediate': 'immediate'}.get(order)
    policy, answers, _ = replay(binary, shape+b' '+str(classes).encode(), teach, [x for _, _, x in unknown], control)
    result = []
    for a in range(2):
        pairs = [(row, y) for row, (s, y, _) in zip(answers, unknown, strict=True) if s == a]
        if not pairs:
            continue
        totals = [sum(row[j] == y for row, y in pairs) for j in [0, 1, 2, *range(5, len(pairs[0][0]))]]
        result.append((a, totals, sum(row[3] for row, _ in pairs)))
    return task, policy, result


def senses(binary, source):
    with open(source, 'rb') as f:
        shape = f.readline().strip()
        rows = []
        for row in f:
            s, g, y, x = row.rstrip().split(maxsplit=3)
            rows.append((int(s), int(g), int(y), x))
    held = sorted({g for s, g, _, _ in rows if not s})
    tasks = []
    for mode in ([1, 2, 3] if any(s for s, _, _, _ in rows) else [1]):
        for order in (['forward', 'backward', 'blocked', 'sight-first', 'no-change'] if mode == 3 else ['forward', 'backward', 'immediate']):
            for f in ([0] if mode == 2 else held):
                tasks.append((mode, f, order))
    summary = {}
    print("mode order fold, branch wins/losses, change at, scales parent/left/right, cells live/kept, routing words, split left/right")
    print("per sense, answers right for selected/shared/split/fixed scales, followed by paths routed right")
    with ThreadPoolExecutor(max_workers=4) as workers:
        for (mode, f, order), policy, result in workers.map(lambda t: fold(binary, shape, rows, t), tasks):
            print(mode, order, f, *policy, end='')
            for sense, totals, right in result:
                print(" |", sense, *totals, "route", right, end='')
                key = (mode, order, sense)
                acc = summary.setdefault(key, [0]*len(totals))
                for i, n in enumerate(totals):
                    acc[i] += n
            print(flush=True)
    for key, counts in summary.items():
        print("total", *key, *counts)



def dialogue(binary):
    """The same openings have two uses. Both the positive and negative controls
    are evaluated on open names. No label or test-only feature is sent."""
    from itertools import chain
    import return_panel as words

    def decorated(k, varied):
        for x in words.relations(varied):
            yield x[:-1] + ['?']*k + x[-1:]

    def queries(k):
        for name, x, y in words.questions():
            yield name, x + ['?']*k, y

    tests = {}
    for key, mode, teach, ask, bad in [
        ('old-shared', 'original', 1, 1, 'no'),
        ('one-shared', 'one', 1, 1, 'no'),
        ('shared', 'learn', 1, 1, 'no'),
        ('unfamiliar', 'learn', 0, 1, 'no'),
        ('old-damaged', 'original', 0, 0, 'last'),
        ('damaged', 'learn', 0, 0, 'last'),
        ('long-damaged', 'learn', 8, 8, 'early'),
    ]:
        print(key)
        damage = [['pebble', 'n0']]
        train = chain(decorated(teach, False), damage if bad == 'early' else [],
                      words.shells(), damage if bad == 'last' else [])
        tests[key] = words.test(binary, train, chain(queries(ask), words.closures()), mode=mode)

    def teaching():
        yield from words.shells()
        for i in range(128):
            x, y = f'n{i%32}', f'n{(i+1+i//32)%32}'
            yield [x, 'asks', x]
            yield [x, 'asks', 'tower', y, 'pear', x]
            yield [x, 'asks', x]
            yield [x, 'asks', 'pebble', y, 'reed', y]
            yield [x, 'asks', x]

    def outside():
        for i in range(32):
            x, y = f'outer{i}', f'inner{i}'
            yield 'restore', [x, 'asks', 'tower', y, 'pear'], x
            yield 'keep', [x, 'asks', 'pebble', y, 'reed'], y

    for mode in ('learn', 'cut'):
        print('two uses', mode)
        tests[mode] = words.test(binary, teaching(), outside(), mode=mode)
    return tests


def collision(binary):
    """Two paths with equal whole mass and area. Change only what follows."""
    paths = [b' '.join([b'5 0' if a == 'a' else b'0 5' for a in word for _ in range(4)])
             for word in ('abba', 'baab')]
    separate = [str(i+1).encode()+b' '+paths[i] for _ in range(15) for i in (0, 1)]
    same = [b'1 '+paths[i % 2] for i in range(120)]
    results = []
    for teach in (same, separate, separate+same, separate+same+separate):
        policy, answers, before = replay(binary, b'16 2 2', teach, paths)
        print('taught', len(teach), 'pooled stage', policy[3], 'cells', policy[7], 'answers', *[x[0] for x in answers])
        results.append((policy, answers, before))
    return results


if __name__ == '__main__':
    if len(sys.argv) not in (2, 3):
        raise SystemExit(__doc__)
    collision(sys.argv[1])
    dialogue(sys.argv[1])
    if len(sys.argv) == 3:
        senses(sys.argv[1], Path(sys.argv[2]))
