"""The held set's items read in either case: for each lowercase row, the items of the write's first line that stand as the reference's
item at the same place, compared exactly and with case folded (a ruler beside the cross panel)."""
import sys
X = sys.argv[1]
for n in sys.argv[2:]:
    for b in (0, 1, 3):
        try: rows = [l.rstrip('\n').split('\t') for l in open(f'{X}/cross_{n}_b{b}/forms.written', newline='\n')]
        except FileNotFoundError: continue
        out = []
        for kind in ('copy-lowercase', 'reverse-lowercase', 'close-lowercase', 'reverse-capitals'):
            exact = fold = total = 0
            for label, _, w, r in rows:
                if label.split(':')[1] != kind: continue
                ws, rs = w.split('\\n')[0].split(' '), r.split(' ')
                exact += sum(x == y for x, y in zip(ws, rs)); fold += sum(x.lower() == y.lower() for x, y in zip(ws, rs)); total += len(rs)
            out.append(f'{kind} {exact}/{total} either-case {fold}/{total}')
        print(f'{n} b{b} | ' + ' | '.join(out))
