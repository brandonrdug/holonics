import sys
X = sys.argv[1]
seen = ['copy-digits','copy-capitals','copy-brackets','reverse-digits','reverse-brackets','close-digits','close-capitals','close-brackets']
groups = {'seen': seen, 'pair': ['reverse-capitals'], 'set': ['copy-lowercase','reverse-lowercase','close-lowercase']}
for n in sys.argv[2:]:
    for b in (0, 1, 3):
        try: rows = [l.rstrip('\n').split('\t') for l in open(f'{X}/cross_{n}_b{b}/forms.written', newline='\n')]
        except FileNotFoundError: continue
        whole, items, lens = {}, {}, {}
        for label, _, w, r in rows:
            k = label.split(':')[1]; first = w.split('\\n')[0]
            whole[k] = whole.get(k, 0) + (first == r)
            ws, rs = first.split(' '), r.split(' ')
            m, t = items.get(k, (0, 0)); items[k] = (m + sum(x == y for x, y in zip(ws, rs)), t + len(rs))
            a, c = lens.get(k, (0, 0)); lens[k] = (a + (len(ws) == len(rs)), c + 1)
        out = [f"{g} {sum(whole[k] for k in ks)} ({sum(items[k][0] for k in ks)}/{sum(items[k][1] for k in ks)}, len {sum(lens[k][0] for k in ks)})" for g, ks in groups.items()]
        per = ' '.join(f"{k}={whole[k]}({items[k][0]}/{items[k][1]})" for k in whole if k.startswith(('product','copy','reverse','close')))
        print(f'{n} b{b} | ' + ' | '.join(out)); print(f'   {per}')
