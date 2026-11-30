import numpy as np, sys
A, D = 257, 224
def tables(path):
    with open(path, 'rb') as f:
        f.readline(); f.readline()
        buf = f.read(8_000_000)
    n = 3 * (A + 1) * D
    toks = buf.split(None, n)[:n]
    return np.array(toks, dtype=np.int64).astype(np.float64).reshape(3, A + 1, D) / 65536.0
def codec(path):
    lines = open(path).read().split('\n')
    return {int(b): c for c, b in enumerate(lines[1].split())}
def share(v, S):
    if len(S) == 0: return 0.0
    q, _ = np.linalg.qr(S.T)
    return float(((q.T @ v) ** 2).sum() / (v ** 2).sum())
def cls(by, s): return [by[ord(ch)] for ch in s]
def main(d):
    t = tables(d + '/' + sys.argv[2]); by = codec(d + '/CODEC')
    dig, cap, low = cls(by, '0123456789'), cls(by, 'ABCDEFGHIJKLMNOPQRSTUVWXYZ'), cls(by, 'abcdefghijklmnopqrstuvwxyz')
    bro, brc = cls(by, '([{<'), cls(by, ')]}>')
    met = list(range(99))
    for ti, name in enumerate(['enc', 'before', 'after']):
        E = t[ti]
        nm = np.sqrt((E[met] ** 2).sum(1)); nu = np.sqrt((E[99:257] ** 2).sum(1))
        mean = E[met].mean(0)
        C = E[met] - mean
        s = np.linalg.svd(C, compute_uv=False) ** 2
        part = s.sum() ** 2 / (s ** 2).sum()
        cum = np.cumsum(s) / s.sum()
        print(f'TABLE {name} met_norm_mean={nm.mean():.3f} unmet_norm_mean={nu.mean():.3f} mean_row_norm={np.sqrt((mean**2).sum()):.3f} participation={part:.1f} top13={cum[12]:.3f} top16={cum[15]:.3f} top26={cum[25]:.3f} top32={cum[31]:.3f} top64={cum[63]:.3f}')
        def rep(tag, held, shown):
            S = E[shown]
            raw = np.mean([share(E[h], S) for h in held])
            hm = E[held].mean(0)
            ident = np.mean([share(E[h] - hm, S) for h in held])
            idpow = np.mean([((E[h] - hm) ** 2).sum() / (E[h] ** 2).sum() for h in held])
            print(f'  SPAN {name} {tag}: held={len(held)} shown={len(shown)} row_inside={raw:.3f} identity_inside={ident:.3f} identity_share_of_row={idpow:.3f}')
        rep('reverse-shown(digits+brackets) -> capitals', cap, dig + bro + brc)
        rep('reverse-shown(digits+brackets) -> lowercase', low, dig + bro + brc)
        rep('copy-shown(digits+capitals+brackets) -> lowercase', low, dig + cap + bro + brc)
        rep('digits -> capitals', cap, dig)
        rep('capitals -> lowercase', low, cap)
        # planted control: a shown symbol against the others of its move's set
        for tag, own, others in [('digit in other reverse-shown', dig, dig + bro + brc), ('capital in other copy-shown', cap, dig + cap + bro + brc)]:
            v = []
            for h in own:
                S = E[[c for c in others if c != h]]
                hm = E[[c for c in own if c != h]].mean(0)
                v.append((share(E[h], S), share(E[h] - hm, S)))
            v = np.array(v).mean(0)
            print(f'  LOO  {name} {tag}: row_inside={v[0]:.3f} identity_inside={v[1]:.3f}')
        # cosines
        def cosm(X, Y, same):
            Xn = X / np.linalg.norm(X, axis=1, keepdims=True); Yn = Y / np.linalg.norm(Y, axis=1, keepdims=True)
            M = Xn @ Yn.T
            if same: return float((M.sum() - np.trace(M)) / (M.size - len(M)))
            return float(M.mean())
        print(f'  COS  {name} digit:digit={cosm(E[dig],E[dig],True):.3f} cap:cap={cosm(E[cap],E[cap],True):.3f} low:low={cosm(E[low],E[low],True):.3f} digit:cap={cosm(E[dig],E[cap],False):.3f} cap:low={cosm(E[cap],E[low],False):.3f} capK:lowk={float(np.mean([E[c]@E[l]/np.linalg.norm(E[c])/np.linalg.norm(E[l]) for c,l in zip(cap,low)])):.3f}')
    # the word's fit on the met rows of enc
    E = t[0][met]; C = E - E.mean(0); tot = (C ** 2).sum()
    rng = np.random.default_rng(7)
    def fit(keys, rings):
        # additive least squares by design matrix
        cols = []
        for j, m in enumerate(rings):
            X = np.zeros((len(keys), m)); X[np.arange(len(keys)), keys[:, j]] = 1; cols.append(X)
        X = np.hstack(cols)
        B, *_ = np.linalg.lstsq(X, C, rcond=None)
        R = C - X @ B
        return 1 - (R ** 2).sum() / tot, B, X
    for rings in [(3, 5, 7), (5, 7, 9), (9, 11), (5, 7, 8, 9), (7, 8, 9, 11)]:
        rank = sum(m - 1 for m in rings)
        s = np.linalg.svd(C, compute_uv=False) ** 2
        pca = s[:rank].sum() / s.sum()
        drawn = np.mean([fit(np.stack([rng.integers(0, m, 99) for m in rings], 1), rings)[0] for _ in range(20)])
        number = fit(np.stack([np.arange(99) % m for m in rings], 1), rings)[0]
        best = (0, None)
        for start in range(4):
            keys = np.stack([rng.integers(0, m, 99) for m in rings], 1)
            for rnd in range(25):
                moved = 0
                for j, m in enumerate(rings):
                    _, B, X = fit(keys, rings)
                    off = sum(rings[:j])
                    base = C - X @ B + B[off + keys[:, j]]  # residual with ring j's own term put back
                    cand = ((base[:, None, :] - B[off:off + m][None, :, :]) ** 2).sum(2)
                    new = cand.argmin(1)
                    moved += int((new != keys[:, j]).sum()); keys[:, j] = new
                if moved == 0: break
            sh = fit(keys, rings)[0]
            if sh > best[0]: best = (sh, keys.copy(), rnd)
        keys = best[1]
        distinct = len({tuple(k) for k in keys})
        names = {c: chr(b) for b, c in by.items() if c < 99 and 32 < b < 127}
        groups = []
        for r in range(rings[0]):
            groups.append(''.join(names.get(c, '') for c in range(99) if keys[c, 0] == r))
        print(f'WORD rings={rings} rows={sum(rings)} rank={rank} pca_bound={pca:.3f} drawn_key={drawn:.3f} numbering_key={number:.3f} located_key={best[0]:.3f} distinct_keys={distinct}/99 rounds={best[2]}')
        print('   ring0 groups: ' + ' | '.join(groups))
if __name__ == "__main__": main(sys.argv[1])
