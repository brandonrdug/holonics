"""The terrain's held panel (November 21): for each of the world's six kinds, 16 held expressions (FNV-1a of the expression's octets, mixed,
modulo 16 is zero, as `athena::world::held`), each after three unheld records of its kind, written `EXPRESSION = ANSWER` a line, the
held one's answer the reference. A ruler outside the machine; the world's law mirrored from crates/athena/src/world.rs (at 8d019d50).

`python3 tools/terrain_panel.py OUT [BEFORE]` writes the panel with `BEFORE` records before each held one (3 where not given: the
panel of November 21, byte for byte). The 96 held records and the three records nearest each are the same at every `BEFORE`: fewer
drops the earliest, more sets further unheld records of the kind in front (a second key stream), so two counts differ only by how
many records stand behind the held one. Why (November 30): the panel of November 21 set a held record fourth in its region while the
line's regions held two records from that evening on, so its score read a place the line did not compare; a panel is read at each
count of records before, a write's score by the depth of its chain.

`python3 tools/terrain_panel.py cut IN BEFORE OUT` writes any panel of that form (the sentence world's, `write-sentence-panel`) with
its prompts cut to their last `BEFORE` records and the held expression.

`python3 tools/terrain_panel.py score NAME=DIR ...` reads `write-next` reads of a panel (`DIR/forms.written`) and prints, a read, the
rows whose write up to its first line feed is the reference answer, by kind (`SCORE`), and the items of those writes that stand as
the reference's item at the same place (`ITEMS`, a record's items its answer's words): an agreement with the reference at the
panel's reader.

`python3 tools/terrain_panel.py transfer OUT [BEFORE [own]]` writes the move on other symbols (November 30): 16 copies and 16
reversals of two to seven items on each of two sets of symbols the world never copies, the lowercase letters and the three opening
brackets, each after `BEFORE` unheld records of its kind as the world writes them, on digits (none where not given), or, with the
word `own`, after `BEFORE` records of its kind on the row's own symbols (the move shown once on the new set). Why: a copy is a
relation between places (the item at this place of the expression behind), so it should carry to symbols it never moved; a write
that keeps the place and takes a digit reads the move whole and the symbol from the context's habit. A ruler: she trains on none
of these rows."""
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
SETS = {'letters': 'abcdefghijklmnopqrstuvwxyz', 'brackets': '([{'}
def transfer(before, own=False):
    """The move on other symbols: for copy and reverse on each set, 16 rows after `before` records of the kind, on digits as the
    world writes them or, with `own`, on the row's own set."""
    rng, ctx = random.Random(20261130_1), random.Random(20261130_2)
    def moved(kind, symbols, r):
        d = [r.choice(symbols) for _ in range(2 + r.randrange(6))]
        return f'{kind} ' + ' '.join(d), ' '.join(d if kind == 'copy' else reversed(d))
    out = []
    for name, symbols in SETS.items():
        for kind in ('copy', 'reverse'):
            for n in range(16):
                e, a = moved(kind, symbols, rng)
                shown = [' = '.join(moved(kind, symbols, ctx)) for _ in range(before)] if own else unheld(kind, ctx, before)
                out.append(f'terrain:{kind}-{name}:h{n}\t' + ''.join(c + '\\n' for c in shown) + f'{e} = \t{a}')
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
        whole, items = {}, {}
        rows = [l.rstrip('\n').split('\t') for l in open(d + '/forms.written', newline='\n')]
        # `hnn write` writes its fields as `hex:`, the line's writes as escaped text: both read as escaped text
        text = lambda f: bytes.fromhex(f[4:]).decode('utf-8', 'replace').replace('\n', '\\n') if f.startswith('hex:') else f
        rows = [[r[0]] + [text(x) for x in r[1:]] for r in rows]
        for label, _, written, reference in rows:
            kind, first = label.split(':')[1], written.split('\\n')[0]
            whole[kind] = whole.get(kind, 0) + (first == reference)
            # the items of the write that stand as the reference's item at the same place
            w, r = first.split(' '), reference.split(' ')
            m, t = items.get(kind, (0, 0))
            items[kind] = (m + sum(x == y for x, y in zip(w, r)), t + len(r))
        print(f'SCORE {name} whole={sum(whole.values())}/{len(rows)} ' + ' '.join(f'{k}={v}' for k, v in whole.items()))
        print(f'ITEMS {name} ' + ' '.join(f'{k}={m}/{t}' for k, (m, t) in items.items()))
if __name__ == '__main__':
    if sys.argv[1] == 'score':
        score([a.split('=', 1) for a in sys.argv[2:]])
    elif sys.argv[1] == 'transfer':
        out = transfer(int(sys.argv[3]) if len(sys.argv) > 3 else 0, sys.argv[4:5] == ['own'])
        open(sys.argv[2], 'w').write('\n'.join(out) + '\n')
        print(len(out), 'rows')
    elif sys.argv[1] == 'cut':
        out = cut(open(sys.argv[2]).read().splitlines(), int(sys.argv[3]))
        open(sys.argv[4], 'w').write('\n'.join(out) + '\n')
        print(len(out), 'rows')
    else:
        out = panel(int(sys.argv[2]) if len(sys.argv) > 2 else 3)
        open(sys.argv[1], 'w').write('\n'.join(out) + '\n')
        print(len(out), 'rows')
