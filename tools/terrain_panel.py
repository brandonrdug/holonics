"""The terrain's held panel (November 21): for each of the world's six kinds, 16 held expressions (FNV-1a of the expression's octets, mixed,
modulo 16 is zero, as `athena::world::held`), each after three unheld records of its kind, written `EXPRESSION = ANSWER` a line, the
held one's answer the reference. A ruler outside the machine; the world's law mirrored from crates/athena/src/world.rs.

`python3 tools/terrain_panel.py OUT [BEFORE]` writes the panel with `BEFORE` records before each held one (3 where not given: the
panel of November 21, byte for byte). The 96 held records and the three records nearest each are the same at every `BEFORE`: fewer
drops the earliest, more sets further unheld records of the kind in front (a second key stream), so two counts differ only by how
many records stand behind the held one. Why (November 30): the panel of November 21 set a held record fourth in its region while the
line's regions held two records from that evening on, so its score read a place the line did not compare; a panel is read at each
count of records before, a write's score by the depth of its chain.

`python3 tools/terrain_panel.py cut IN BEFORE OUT` writes any panel of that form (the sentence world's, `write-sentence-panel`) with
its prompts cut to their last `BEFORE` records and the held expression.

`python3 tools/terrain_panel.py score NAME=DIR ...` reads `write-next` reads of a panel (`DIR/forms.written`) and prints, a read, the
rows whose write up to its first line feed is the reference answer, by kind: an agreement with the reference at the panel's reader."""
import random, sys
def fnv(b):
    h = 0xCBF29CE484222325
    for x in b:
        h = ((h ^ x) * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF
    return h
M = 0xFFFFFFFFFFFFFFFF
def mix(z):
    z = (z + 0x9E3779B97F4A7C15) & M
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & M
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M
    return z ^ (z >> 31)
held = lambda e: mix(fnv(e.encode())) % 16 == 0
KINDS = ['sum', 'difference', 'product', 'close', 'copy', 'reverse']
def draw(kind, rng):
    def number(most):
        w = 1 + rng.randrange(most)
        low = 0 if w == 1 else 10 ** (w - 1)
        return low + rng.randrange(10 ** w - low)
    if kind == 'sum':
        a, b = number(3), number(3); return f'{a} + {b}', str(a + b)
    if kind == 'difference':
        a, b = number(3), number(3); a, b = max(a, b), min(a, b); return f'{a} - {b}', str(a - b)
    if kind == 'product':
        a, b = number(2), number(1); return f'{a} * {b}', str(a * b)
    if kind == 'close':
        o = [rng.choice('([{') for _ in range(1 + rng.randrange(6))]
        return ' '.join(o), ' '.join({'(': ')', '[': ']', '{': '}'}[c] for c in reversed(o))
    d = [str(rng.randrange(10)) for _ in range(2 + rng.randrange(6))]
    return f'{kind} ' + ' '.join(d), ' '.join(d if kind == 'copy' else reversed(d))
def unheld(kind, rng, count):
    """`count` unheld records of the kind, each `EXPRESSION = ANSWER`."""
    out = []
    while len(out) < count:
        e, a = draw(kind, rng)
        if not held(e):
            out.append(f'{e} = {a}')
    return out
def panel(before):
    """The panel's rows with `before` records before each held one."""
    rng, more = random.Random(20261121), random.Random(20261130)
    out = []
    for kind in KINDS:
        n = 0
        while n < 16:
            e, a = draw(kind, rng)
            if not held(e):
                continue
            # the three nearest records are the first stream's, as the panel of November 21 drew them; further ones the second's
            near = unheld(kind, rng, 3)
            ctx = (unheld(kind, more, max(0, before - 3)) + near)[-before:] if before else []
            out.append(f'terrain:{kind}:h{n}\t' + ''.join(c + '\\n' for c in ctx) + f'{e} = \t{a}')
            n += 1
    return out
def cut(rows, before):
    """A panel's rows with each prompt cut to its last `before` records and its held expression."""
    out = []
    for row in rows:
        label, prompt, reference = row.split('\t')
        parts = prompt.split('\\n')
        if before > len(parts) - 1:
            sys.exit(f'{label}: {len(parts) - 1} records before, fewer than {before}')
        out.append(f'{label}\t' + '\\n'.join(parts[len(parts) - 1 - before:]) + f'\t{reference}')
    return out
def score(reads):
    for name, d in reads:
        whole = {k: 0 for k in KINDS}
        rows = [l.rstrip('\n').split('\t') for l in open(d + '/forms.written')]
        for label, _, written, reference in rows:
            whole[label.split(':')[1]] += written.split('\\n')[0] == reference
        print(f'SCORE {name} whole={sum(whole.values())}/{len(rows)} ' + ' '.join(f'{k}={whole[k]}' for k in KINDS))
if __name__ == '__main__':
    if sys.argv[1] == 'score':
        score([a.split('=', 1) for a in sys.argv[2:]])
    elif sys.argv[1] == 'cut':
        out = cut(open(sys.argv[2]).read().splitlines(), int(sys.argv[3]))
        open(sys.argv[4], 'w').write('\n'.join(out) + '\n')
        print(len(out), 'rows')
    else:
        out = panel(int(sys.argv[2]) if len(sys.argv) > 2 else 3)
        open(sys.argv[1], 'w').write('\n'.join(out) + '\n')
        print(len(out), 'rows')
