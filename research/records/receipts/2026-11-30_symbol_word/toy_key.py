# The planted learner at the lead's build: a tied word on rings with the key u mod m (u a symbol's class, the byte less 28), the cross
# world's shown sets (reverse on ten digits and three openers, copy on those and the capitals), one linear transport a move read through
# the tied face over the 99 met classes. Read: the share the face gives the reference at a held symbol, and how many rings the symbol
# the face prefers shares with the reference, against what a symbol shares by chance.
import numpy as np, sys
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 3
rng = np.random.default_rng(seed)
cls = lambda ch: ord(ch) - 28
met = [0, 1, 2, 3] + list(range(4, 99))
dig = [cls(c) for c in '0123456789']; cap = [cls(c) for c in 'ABCDEFGHIJKLMNOPQRSTUVWXYZ']; low = [cls(c) for c in 'abcdefghijklmnopqrstuvwxyz']
opn = [cls(c) for c in '([{']
A = 99
def word(rings, W=64, key='class'):
    u = np.arange(A) if key == 'class' else rng.permutation(int(np.prod(rings)))[:A]
    keys = np.stack([u % m for m in rings], 1)
    F = [rng.normal(size=(m, W)) / np.sqrt(W) for m in rings]
    Wd = sum(F[j][keys[:, j]] for j in range(len(rings)))
    return Wd / np.linalg.norm(Wd, axis=1, keepdims=True), keys
def train(E, shown, steps=3000, beta=8.0, rate=2e-3):
    D = E.shape[1]; M = np.zeros((D, D)); m1 = np.zeros_like(M); m2 = np.zeros_like(M); X = E[shown]
    for t in range(steps):
        Z = beta * (X @ M.T) @ E.T
        Z -= Z.max(1, keepdims=True); P = np.exp(Z); P /= P.sum(1, keepdims=True)
        P[np.arange(len(shown)), shown] -= 1.0
        G = beta * (P @ E).T @ X / len(shown)
        m1 = 0.875 * m1 + 0.125 * G; m2 = (1 - 1 / 256) * m2 + (1 / 256) * G * G
        M = M - rate * m1 / (np.sqrt(m2) + 1e-8)
    return M
def read(E, M, held, keys, beta=8.0):
    Z = beta * (E[held] @ M.T) @ E.T
    Z -= Z.max(1, keepdims=True); P = np.exp(Z); P /= P.sum(1, keepdims=True)
    top = Z.argmax(1)
    shared = np.array([(keys[t] == keys[h]).sum() for t, h in zip(top, held)])
    chance = np.mean([(keys[a] == keys[h]).sum() for h in held for a in range(A) if a != h])
    exp_shared = float((P * np.array([[(keys[a] == keys[h]).sum() for a in range(A)] for h in held])).sum(1).mean())
    return float(P[np.arange(len(held)), held].mean()), float((top == np.array(held)).mean()), float(shared.mean()), exp_shared, float(chance)
for rings in [(5, 7, 8, 9), (5, 7, 9), (3, 5, 7)]:
    for key in ('class', 'drawn'):
        E, keys = word(rings, key=key)
        S_rev = dig + opn; S_copy = dig + cap + opn
        Mr = train(E, S_rev); Mc = train(E, S_copy)
        rk = np.linalg.matrix_rank(E, tol=1e-6); rr = np.linalg.matrix_rank(E[S_rev], tol=1e-6); rc = np.linalg.matrix_rank(E[S_copy], tol=1e-6)
        pr, tr, sr, er, ch = read(E, Mr, cap, keys); pc, tc, sc, ec, ch2 = read(E, Mc, low, keys)
        ps, ts, _, _, _ = read(E, Mr, S_rev, keys)
        print(f'rings {rings} key {key:5s} span {rk}, reverse shown spans {rr}, copy shown spans {rc} | reverse shown {ps:.2f} | reverse at held capitals: face share {pr:.2f}, preferred {tr:.2f}, rings shared by the face {er:.2f} of {len(rings)} (chance {ch:.2f}) | copy at held lowercase: face share {pc:.2f}, preferred {tc:.2f}, rings shared {ec:.2f} (chance {ch2:.2f})')
