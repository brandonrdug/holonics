import numpy as np, sys
sys.path.insert(0, sys.argv[0].rsplit('/', 1)[0])
from ruler_word import tables, codec, share
by = codec('XB/CODEC'); t = tables(sys.argv[1])
met = list(range(99))
def cls(s): return [by[ord(ch)] for ch in s]
dig, cap, low, bro = cls('0123456789'), cls('ABCDEFGHIJKLMNOPQRSTUVWXYZ'), cls('abcdefghijklmnopqrstuvwxyz'), cls('([{')
S_rev, S_copy = dig + bro, dig + cap + bro
Cs = []
for ti in range(3):
    C = t[ti][met] - t[ti][met].mean(0); Cs.append(C / np.sqrt((C ** 2).sum()))
Call = np.hstack(Cs); tot = (Call ** 2).sum()
rng = np.random.default_rng(11)
def design(keys, rings):
    cols = []
    for j, m in enumerate(rings):
        X = np.zeros((len(keys), m)); X[np.arange(len(keys)), keys[:, j]] = 1; cols.append(X)
    return np.hstack(cols)
def fit(keys, rings):
    X = design(keys, rings); B, *_ = np.linalg.lstsq(X, Call, rcond=None)
    return X, B
def locate(rings, starts=4, rounds=30):
    best = None
    for s in range(starts):
        keys = np.stack([rng.integers(0, m, 99) for m in rings], 1)
        for r in range(rounds):
            moved = 0
            for j, m in enumerate(rings):
                X, B = fit(keys, rings); off = sum(rings[:j])
                base = Call - X @ B + B[off + keys[:, j]]
                new = ((base[:, None, :] - B[off:off + m][None, :, :]) ** 2).sum(2).argmin(1)
                moved += int((new != keys[:, j]).sum()); keys[:, j] = new
            if moved == 0: break
        X, B = fit(keys, rings); sh = 1 - ((Call - X @ B) ** 2).sum() / tot
        if best is None or sh > best[0]: best = (sh, keys.copy())
    return best[1]
def drawn(rings):
    M = int(np.prod(rings)); p = rng.permutation(M)[:99]
    return np.stack([p % m for m in rings], 1)
def report(tag, keys, rings):
    X, B = fit(keys, rings); W = X @ B
    held = 1 - ((Call - W) ** 2).sum() / tot
    per = [1 - ((Cs[i] - W[:, i * 224:(i + 1) * 224]) ** 2).sum() for i in range(3)]
    def ident(hset, shown):
        hm = W[hset].mean(0)
        v = [share(W[h] - hm, W[shown]) for h in hset if ((W[h] - hm) ** 2).sum() > 1e-12]
        return float(np.mean(v)) if v else float('nan')
    dk = len({tuple(k) for k in keys})
    # how many keys are told apart within a set
    def within(s): return len({tuple(keys[c]) for c in s})
    print(f'{tag:28s} rings={rings} word holds {held:.3f} of the three tables (enc {per[0]:.3f}, before {per[1]:.3f}, after {per[2]:.3f}); keys apart {dk}/99, digits {within(dig)}/10 capitals {within(cap)}/26 lowercase {within(low)}/26; '
          f'rank shown: reverse {np.linalg.matrix_rank(X[S_rev])}, copy {np.linalg.matrix_rank(X[S_copy])} of {np.linalg.matrix_rank(X)}; '
          f"capital's word inside reverse's shown {ident(cap, S_rev):.2f}; lowercase's word inside copy's shown {ident(low, S_copy):.2f}")
for rings in [(3, 5, 7), (5, 7, 9), (5, 7, 8, 9)]:
    report('located from her rows', locate(rings), rings)
    for k in range(2): report('drawn', drawn(rings), rings)
