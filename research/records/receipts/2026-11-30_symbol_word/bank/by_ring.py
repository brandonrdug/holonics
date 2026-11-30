# A ruler on written panels: for each kind, (1) how often the written symbol holds the reference's residue on each ring of the
# state's own key, beside the chance a symbol of the reference's own set does; (2) where the written symbol stands in the row's
# source: at the reference's place, at the place a copy would take (the same index from the front), elsewhere in the source, or
# nowhere in it.   by_ring.py STATE PANEL/forms.written...
import sys, collections
P, key = None, None
for line in open(sys.argv[1], 'rb'):
    if line.startswith(b'word '): P = [int(x) for x in line.split()[1:] if x.isdigit()]
    if line.startswith(b'key '): key = [int(x) for x in line.split()[1:]]
if key is None:
    key = [(u % m) for u in range(258) for m in P]
k = len(P); addr = lambda ch: tuple(key[(ord(ch) - 28) * k: (ord(ch) - 28) * k + k])
digits = '0123456789'; caps = 'ABCDEFGHIJKLMNOPQRSTUVWXYZ'; lows = caps.lower()
def own_set(c): return lows if c.islower() else caps if c.isupper() else digits if c.isdigit() else None
ring = collections.defaultdict(lambda: [0] * k); chance = collections.defaultdict(lambda: [0.0] * k); n = collections.Counter(); where = collections.defaultdict(collections.Counter)
for path in sys.argv[2:]:
    for line in open(path, newline='\n'):
        label, prompt, w, r = line.rstrip('\n').split('\t')
        parts = label.split(':')
        if len(parts) < 2 or '-' not in parts[1]: continue
        kind = parts[1]; move = kind.split('-')[0]
        if move not in ('copy', 'reverse'): continue
        last = prompt.split('\\n')[-1]
        src = last.split('=')[0].split() if '=' in last else []
        src = [s for s in src if len(s) == 1]
        ws, rs = w.split('\\n')[0].split(' '), r.split(' ')
        while ws and ws[0] == '': ws.pop(0)
        for i, y in enumerate(rs):
            x = ws[i] if i < len(ws) else ''
            if len(x) != 1 or len(y) != 1 or not (32 <= ord(x) < 127) or own_set(y) is None: where[kind]['no symbol'] += 1; continue
            n[kind] += 1
            for j in range(k):
                ring[kind][j] += addr(x)[j] == addr(y)[j]
                chance[kind][j] += sum(addr(s)[j] == addr(y)[j] for s in own_set(y)) / len(own_set(y))
            m = len(rs); other = (m - 1 - i)  # the index the other order would read
            if x == y: where[kind]['the reference'] += 1
            elif other < len(src) and i < len(src) and x == (src[i] if move == 'reverse' else src[m - 1 - i] if m - 1 - i < len(src) else None): where[kind]['the other order\'s item'] += 1
            elif x in src: where[kind]['elsewhere in the source'] += 1
            elif own_set(x) == own_set(y): where[kind]['its set, not in the source'] += 1
            else: where[kind]['another set'] += 1
print('periods', P)
for kind in sorted(n):
    print(f'{kind:18s} items={n[kind]:4d} holds the reference\'s residue on ring ' + '  '.join(f'{P[j]}: {ring[kind][j] / n[kind]:.2f} (chance in its set {chance[kind][j] / n[kind]:.2f})' for j in range(k)))
    print(f'{"":18s} stands at: ' + ', '.join(f'{a} {b}' for a, b in where[kind].most_common()))
