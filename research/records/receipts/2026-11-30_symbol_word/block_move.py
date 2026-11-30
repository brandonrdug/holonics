# A ruler: between two saved states of one declaration, how far each of the class-indexed blocks moved, by set of symbols.
# usage: block_move.py START END    (state text files; the material is line 3)
import sys, numpy as np
A, D, TM2 = 257, 224, 32
def material(path):
    with open(path, 'rb') as f:
        f.readline(); f.readline(); line = f.readline()
    return np.array(line.split(), dtype=np.int64)
a, b = material(sys.argv[1]), material(sys.argv[2])
n = min(len(a), len(b))
enc, before, after = 0, (A + 1) * D, 2 * (A + 1) * D
read_bias = 1000448; mb = read_bias + A; ma = mb + (A + 1) * TM2
cls = lambda ch: ord(ch) - 28
sets = {'digits': [cls(c) for c in '0123456789'], 'capitals': [cls(c) for c in 'ABCDEFGHIJKLMNOPQRSTUVWXYZ'],
        'lowercase': [cls(c) for c in 'abcdefghijklmnopqrstuvwxyz'], 'brackets': [cls(c) for c in '([{)]}']}
def rows(m, base, w, idx): return np.stack([m[base + c * w: base + (c + 1) * w] for c in idx]).astype(float)
def ident(R): return R - R.mean(0, keepdims=True)
def cosmean(R):
    U = R / (np.linalg.norm(R, axis=1, keepdims=True) + 1e-9); G = U @ U.T; k = len(R)
    return (G.sum() - k) / (k * (k - 1))
print(f'material start={len(a)} end={len(b)}')
for name, base, w in [('enc', enc, D), ('before', before, D), ('after', after, D), ('moment_before', mb, TM2), ('moment_after', ma, TM2)]:
    for s, idx in sets.items():
        Ra, Rb = rows(a, base, w, idx), rows(b, base, w, idx)
        Ia, Ib = ident(Ra), ident(Rb)
        print(f'{name:14s} {s:9s} row norm {np.linalg.norm(Ra, axis=1).mean() / 65536:7.3f} -> {np.linalg.norm(Rb, axis=1).mean() / 65536:7.3f}  moved {np.linalg.norm(Rb - Ra, axis=1).mean() / 65536:6.3f}  identity norm {np.linalg.norm(Ia, axis=1).mean() / 65536:6.3f} -> {np.linalg.norm(Ib, axis=1).mean() / 65536:6.3f}  identity moved {np.linalg.norm(Ib - Ia, axis=1).mean() / 65536:6.3f}  cos among the set {cosmean(Ra):+.2f} -> {cosmean(Rb):+.2f}')
rb_a, rb_b = a[read_bias:read_bias + A].astype(float), b[read_bias:read_bias + A].astype(float)
for s, idx in sets.items():
    print(f'read_bias      {s:9s} mean {rb_a[idx].mean() / 65536:+.3f} -> {rb_b[idx].mean() / 65536:+.3f}  spread {rb_a[idx].std() / 65536:.3f} -> {rb_b[idx].std() / 65536:.3f}')
# every other block as one: the material between the tables and read_bias, and after the moments
for name, lo, hi in [('q..read (the readers)', 3 * (A + 1) * D, read_bias), ('after the moments', ma + (A + 1) * TM2, n)]:
    x, y = a[lo:hi].astype(float), b[lo:hi].astype(float)
    print(f'{name:22s} entries={hi - lo} rms {np.sqrt((x * x).mean()) / 65536:.4f}  moved rms {np.sqrt(((y - x) ** 2).mean()) / 65536:.4f}')
