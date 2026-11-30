# A ruler: for a held kind's written items, how many rings the written symbol shares with the reference symbol and with the nearest
# source symbol, under the key u mod m (u the class: byte - 28 for a printable byte), against what a shown symbol shares by chance.
import sys, collections
P = [int(x) for x in sys.argv[1].split(',')]
cls = lambda ch: ord(ch) - 28
def shared(a, b): return sum(cls(a) % m == cls(b) % m for m in P)
digits = '0123456789'; caps = 'ABCDEFGHIJKLMNOPQRSTUVWXYZ'; lows = caps.lower(); opens = '([{'
shown = {'copy': digits + caps + opens, 'reverse': digits + opens, 'close': digits + caps + opens}
tot = collections.defaultdict(lambda: [0, 0, 0.0, 0.0, 0, 0])
for path in sys.argv[2:]:
    for line in open(path, newline='\n'):
        label, prompt, w, r = line.rstrip('\n').split('\t')
        parts = label.split(':')
        if len(parts) < 2 or '-' not in parts[1]: continue
        kind = parts[1]; move = kind.split('-')[0]
        ws, rs = w.split('\\n')[0].split(' '), r.split(' ')
        for x, y in zip(ws, rs):
            if len(x) != 1 or len(y) != 1: continue
            t = tot[kind]; t[0] += 1; t[1] += (x == y); t[2] += shared(x, y)
            pool = shown.get(move, digits)
            t[3] += sum(shared(s, y) for s in pool) / len(pool)
            best = max(shared(s, y) for s in pool)
            t[4] += (x in pool and shared(x, y) == best and x != y); t[5] += (x in pool)
for kind in sorted(tot):
    n, same, sh, ch, nearest, inpool = tot[kind]
    print(f'{kind:20s} items={n:4d} same={same:4d} rings shared written:reference={sh / n:.2f} chance over the shown={ch / n:.2f} written a shown symbol={inpool:4d} of which a nearest by word={nearest:4d}')
