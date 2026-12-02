import gzip, numpy as np, sys
D = sys.argv[1]
def imgs(n): 
    b = gzip.open(f"{D}/{n}-images-idx3-ubyte.gz").read(); return np.frombuffer(b, np.uint8, offset=16).reshape(-1, 28, 28)
def labs(n):
    b = gzip.open(f"{D}/{n}-labels-idx1-ubyte.gz").read(); return np.frombuffer(b, np.uint8, offset=8)
tr, te = imgs("train"), imgs("t10k")
x = tr.reshape(-1).astype(int)
h = np.bincount(x, minlength=256); N = h.sum()
print("pixels", N, "zero share %.4f" % (h[0] / N))
top = np.argsort(h)[::-1][:8]
print("heaviest values", [(int(v), round(h[v] / N, 4)) for v in top])
# water-filling equal-mass chart with atoms, K=13
K = 13
def chart(h, K):
    atoms = set()
    while True:
        rest = [v for v in range(len(h)) if v not in atoms]
        M = sum(h[v] for v in rest); L = K - len(atoms)
        new = {v for v in rest if h[v] * L > M}
        if not new: break
        atoms |= new
    return sorted(atoms), M, L
a, M, L = chart(h, K)
print("atoms", a, "rest mass share %.4f" % (M / N), "levels for the rest", L)
# continuity: ink pixel (>= level of half) in row r, is there ink in row r-1 within +-1 column?
ink = tr >= 128
above = np.zeros_like(ink); above[:, 1:, :] = ink[:, :-1, :]
near = above.copy(); near[:, :, 1:] |= above[:, :, :-1]; near[:, :, :-1] |= above[:, :, 1:]
rows_with_above = ink[:, 1:, :]
print("ink share %.4f" % ink.mean(), " ink with ink in the row above within one column: %.3f" % (near[:, 1:, :][rows_with_above].mean()),
      " same column only: %.3f" % (above[:, 1:, :][rows_with_above].mean()))
# raster as a wave: lag autocorr of the flattened stream over the whole training stream
s = (tr.reshape(-1).astype(float) - tr.mean())
for lag in (1, 2, 27, 28, 29, 56, 84, 392, 784):
    print("lag", lag, "corr %.3f" % (np.dot(s[:-lag], s[lag:]) / np.dot(s, s)))
