#!/usr/bin/env python3
"""How often an octet that is no text (past 0x7F, or a control octet other than tab, newline and return) truly follows eight plain
octets in her held rows, by slice: the reference for the face's mass on such octets at those places (`hnn observe STATE HELD
tail=1`). A ruler; the lead, December 5.  usage: foreign_after_plain.py STORE600.tsv"""
import sys, collections
def unesc(t):
    if t.startswith('hex:'):
        h = t[4:]
        return bytes(int(h[2 * i:2 * i + 2], 16) for i in range(len(h) // 2))
    out = bytearray(); i = 0; b = t.encode('utf-8', 'surrogateescape')
    while i < len(b):
        if b[i] == 92 and i + 1 < len(b):
            out.append({110: 10, 116: 9, 114: 13, 92: 92}.get(b[i + 1], b[i + 1])); i += 2
        else:
            out.append(b[i]); i += 1
    return bytes(out)
plain = lambda o: 0x20 <= o < 0x7F or o in (9, 10, 13)
st = collections.defaultdict(lambda: [0, 0])
for line in open(sys.argv[1], encoding='utf-8', errors='surrogateescape'):
    f = line.rstrip('\n').split('\t')
    if len(f) < 3:
        continue
    t = unesc(f[1]) + unesc(f[2])
    s = st[f[0].split(':')[1] if ':' in f[0] else '?']
    for j in range(8, len(t)):
        if all(plain(o) for o in t[j - 8:j]):
            s[0] += 1
            s[1] += not plain(t[j])
print("slice places-after-eight-plain share-no-text")
for k, (n, x) in sorted(st.items()):
    print(f"{k} {n} {x / n:.4f}")
