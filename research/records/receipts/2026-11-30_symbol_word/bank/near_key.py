# A ruler: for each kind's written items, how many rings the written symbol shares with the reference symbol under the key a word
# state holds (its `word` and `key` lines), against what a symbol of the move's shown sets shares with the reference by chance.
#   near_key.py STATE PANEL/forms.written...
import sys, collections
P, key = None, None
for line in open(sys.argv[1], 'rb'):
    if line.startswith(b'word '): P = [int(x) for x in line.split()[1:] if x.isdigit()]
    if line.startswith(b'key '): key = [int(x) for x in line.split()[1:]]
if key is None:
    A = 258; key = [(u % m) for u in range(A) for m in P]
k = len(P); addr = lambda ch: tuple(key[(ord(ch) - 28) * k: (ord(ch) - 28) * k + k])
def shared(a, b): return sum(x == y for x, y in zip(addr(a), addr(b)))
digits = '0123456789'; caps = 'ABCDEFGHIJKLMNOPQRSTUVWXYZ'; lows = caps.lower(); opens = '([{'
shown = {'copy': digits + caps + opens, 'reverse': digits + opens, 'close': digits + caps + opens}
tot = collections.defaultdict(lambda: [0, 0, 0.0, 0.0, 0, collections.Counter()])
for path in sys.argv[2:]:
    for line in open(path, newline='\n'):
        label, prompt, w, r = line.rstrip('\n').split('\t')
        parts = label.split(':')
        if len(parts) < 2 or '-' not in parts[1]: continue
        kind = parts[1]; move = kind.split('-')[0]
        ws, rs = w.split('\\n')[0].split(' '), r.split(' ')
        for x, y in zip(ws, rs):
            if len(x) != 1 or len(y) != 1 or not (32 <= ord(x) < 127): continue
            t = tot[kind]; t[0] += 1; t[1] += (x == y); t[2] += shared(x, y)
            pool = shown.get(move, digits)
            t[3] += sum(shared(s, y) for s in pool) / len(pool)
            t[4] += (x.lower() == y.lower()); t[5][shared(x, y)] += 1
print(f'periods {P}; a letter and its capital share {sum(shared(a, a.upper()) for a in lows) / 26:.2f} rings; distinct addresses over digits, capitals, lowercase, brackets: {len(set(addr(c) for c in digits + caps + lows + opens))} of {len(digits + caps + lows + opens)}')
for kind in sorted(tot):
    n, same, sh, ch, either, hist = tot[kind]
    print(f'{kind:20s} items={n:4d} the reference={same:4d} either case={either:4d} rings shared written:reference={sh / n:.2f} chance over the shown={ch / n:.2f} by rings shared ' + ' '.join(f'{j}:{hist[j]}' for j in range(k + 1)))
