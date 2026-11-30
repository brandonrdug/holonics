"""Controls of `tools/terrain_panel.py`: the panel of November 21 byte for byte, the same held records at every count of records
before, and the score of a planted read."""
import hashlib, os, sys, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import terrain_panel as tp

SHA = {
    3: '88f899072c587282ff3fc37af2d3d9390cc6f2976e7302384f1fa07a79584e3a',
    1: '7504671a737f75da0983651cf35829a8bcbd3e3fbceb85a48f7686bba6e3f057',
    0: '48593a87ac15e2e1dec6afad1a0d51c3283de9239b307b9549701cec6d279642',
}
passed = 0
def check(what, ok):
    global passed
    if not ok:
        sys.exit(f'terrain_panel control failed: {what}')
    passed += 1

panels = {b: tp.panel(b) for b in (0, 1, 3, 7)}
for b, sha in SHA.items():
    check(f'the panel with {b} before, byte for byte', hashlib.sha256(('\n'.join(panels[b]) + '\n').encode()).hexdigest() == sha)
for b, rows in panels.items():
    check(f'{b} before: 96 rows, 16 a kind', len(rows) == 96 and all(sum(r.split('\t')[0].split(':')[1] == k for r in rows) == 16 for k in tp.KINDS))
    check(f'{b} before: every prompt holds {b} whole records', all(r.split('\t')[1].count('\\n') == b for r in rows))
    held = [(r.split('\t')[1].split('\\n')[-1], r.split('\t')[2]) for r in rows]
    check(f'{b} before: the held records are the panel\'s', held == [(r.split('\t')[1].split('\\n')[-1], r.split('\t')[2]) for r in panels[3]])
    check(f'{b} before: the held expression is held and no record before it is', all(tp.held(e[:-3]) for e, _ in held) and not any(tp.held(c.split(' = ')[0]) for r in rows for c in r.split('\t')[1].split('\\n')[:-1]))
check('a cut of the panel is the panel with that count before', all(tp.cut(panels[7], b) == panels[b] for b in (0, 1, 3)) and tp.cut(panels[3], 3) == panels[3])
check('7 before ends with the panel\'s three', all(a.split('\t')[1].endswith(b.split('\t')[1]) for a, b in zip(panels[7], panels[3])))
# a planted read: every sum and copy written whole, a line feed and more after; every other row one symbol off
with tempfile.TemporaryDirectory() as d:
    with open(os.path.join(d, 'forms.written'), 'w') as f:
        for r in panels[1]:
            label, prompt, ref = r.split('\t')
            kind = label.split(':')[1]
            f.write(f'{label}\t{prompt}\t{ref + "\\n1 + 1 = 2" if kind in ("sum", "copy") else ref + "0"}\t{ref}\n')
    import io, contextlib
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        tp.score([('planted', d)])
    lines = out.getvalue().strip().split('\n')
    check('the planted read scores 32 of 96, sums and copies whole', lines[0] == 'SCORE planted whole=32/96 sum=16 difference=0 product=0 close=0 copy=16 reverse=0')
    items = {k: tuple(map(int, v.split('/'))) for k, v in (x.split('=') for x in lines[1].split(' ')[2:])}
    check('its items: a whole write holds every item, a write one symbol off all but its last', lines[1].startswith('ITEMS planted ') and items['sum'] == (16, 16) and items['copy'][0] == items['copy'][1] and items['reverse'][0] == items['reverse'][1] - 16 and items['product'] == (0, 16))
# the move on other symbols: 16 rows a kind and set, the same rows at every count before, digit records before, the set's symbols alone
moves = {b: tp.transfer(b) for b in (0, 1, 3)}
kinds = [f'{k}-{n}' for n in tp.SETS for k in ('copy', 'reverse')]
for b, rows in moves.items():
    check(f'transfer, {b} before: 64 rows, 16 a kind and set', len(rows) == 64 and all(sum(r.split('\t')[0].split(':')[1] == k for r in rows) == 16 for k in kinds))
    check(f'transfer, {b} before: the rows are those with none before', [r.split('\t')[1].split('\\n')[-1] for r in rows] == [r.split('\t')[1] for r in moves[0]] and [r.split('\t')[2] for r in rows] == [r.split('\t')[2] for r in moves[0]])
    check(f'transfer, {b} before: {b} unheld digit records of the kind', all(len(c := r.split('\t')[1].split('\\n')[:-1]) == b and all(x.startswith(r.split('\t')[0].split(':')[1].split('-')[0] + ' ') and x.split(' ')[1].isdigit() and not tp.held(x.split(' = ')[0]) for x in c) for r in rows))
shown = tp.transfer(1, True)
check('transfer with its own symbols shown: the same rows, one record before on the row\'s set', [r.split('\t')[1].split('\\n')[-1] for r in shown] == [r.split('\t')[1] for r in moves[0]] and all(len(c := r.split('\t')[1].split('\\n')[:-1]) == 1 and set(c[0].split(' = ')[1].split(' ')) <= set(tp.SETS[r.split('\t')[0].split(':')[1].split('-')[1]]) for r in shown))
for r in moves[0]:
    label, prompt, ref = r.split('\t')
    kind, name = label.split(':')[1].split('-')
    d = prompt[len(kind) + 1:-3].split(' ')
    check(f'{label}: its items are its set\'s and its answer the move', 2 <= len(d) <= 7 and set(d) <= set(tp.SETS[name]) and ref.split(' ') == (d if kind == 'copy' else d[::-1]))
print(f'terrain_panel controls: {passed} passed')
