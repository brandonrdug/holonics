# A planted learner with the engine's row algebra: a tied face, a lane read as a ratio to its own power, per-entry normalized steps.
# A move is a learned linear transport M from the heard symbol's row to the place that writes; z(a) = beta <E(a), M E(u)>.
import numpy as np, itertools, sys
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
dig = list(range(0, 10)); cap = list(range(10, 36)); low = list(range(36, 62)); brk = list(range(62, 70)); oth = list(range(70, 99))
A = 99
def private(Dp=96, common=0.6):
    E = rng.normal(size=(A, Dp))
    for cls in (dig, cap, low, brk, oth):
        c = rng.normal(size=Dp)
        E[cls] = np.sqrt(1 - common) * E[cls] + np.sqrt(common) * c * np.sqrt(Dp) / np.linalg.norm(c) * 1.0
    # a letter's two cases share a direction, as her rows do (cos 0.57)
    for c, l in zip(cap, low):
        E[l] = 0.75 * E[c] + 0.66 * E[l]
    return E / np.linalg.norm(E, axis=1, keepdims=True)
def word(rings, W=32, drawn=True):
    M = int(np.prod(rings)); perm = rng.permutation(M)[:A] if drawn else np.arange(A)
    keys = np.stack([perm % m for m in rings], 1)
    F = [rng.normal(size=(m, W)) / np.sqrt(W) for m in rings]
    Wd = sum(F[j][keys[:, j]] for j in range(len(rings)))
    return Wd / np.linalg.norm(Wd, axis=1, keepdims=True), keys
def train(E, shown, steps=3000, beta=8.0, rate=2e-3, M=None, mask=None):
    D = E.shape[1]
    if M is None: M = np.zeros((D, D))
    m1 = np.zeros_like(M); m2 = np.zeros_like(M)
    X = E[shown]
    for t in range(steps):
        Y = X @ M.T                      # the carried rows
        Z = beta * Y @ E.T               # the tied face over every symbol
        Z -= Z.max(1, keepdims=True); P = np.exp(Z); P /= P.sum(1, keepdims=True)
        P[np.arange(len(shown)), shown] -= 1.0
        G = beta * (P @ E).T @ X / len(shown)     # dL/dM
        if mask is not None: G = G * mask
        m1 = 0.875 * m1 + 0.125 * G; m2 = (1 - 1 / 256) * m2 + (1 / 256) * G * G
        M = M - rate * m1 / (np.sqrt(m2) + 1e-8)
    return M
def read(E, M, held, among=None, beta=8.0):
    Z = beta * (E[held] @ M.T) @ E.T
    if among is not None:
        mask = np.full(A, -1e9); mask[among] = 0; Z = Z + mask
    Z -= Z.max(1, keepdims=True); P = np.exp(Z); P /= P.sum(1, keepdims=True)
    return float(P[np.arange(len(held)), held].mean())
def lanes(*parts): return np.hstack(parts) / np.sqrt(len(parts))
S_copy = dig + cap + brk; S_rev = dig + brk
Ep = private()
rows = []
for name, rings in [('free rows alone', None), ('word (3,5,7)', (3, 5, 7)), ('word (5,7,9)', (5, 7, 9)), ('word (5,7,8,9)', (5, 7, 8, 9))]:
    if rings is None:
        E = Ep; tag = name
        Mc = train(E, S_copy); Mr = train(E, S_rev)
        print(f'{tag:34s} copy shown {read(E, Mc, S_copy):.2f}  copy held lowercase {read(E, Mc, low):.2f} (among letters {read(E, Mc, low, low):.2f})  reverse shown {read(E, Mr, S_rev):.2f}  reverse held capitals {read(E, Mr, cap):.2f} (among capitals {read(E, Mr, cap, cap):.2f})')
        continue
    Wd, keys = word(rings)
    rank = np.linalg.matrix_rank(Wd); rc = np.linalg.matrix_rank(Wd[S_copy]); rr = np.linalg.matrix_rank(Wd[S_rev])
    # tied: the word alone
    E = Wd
    Mc = train(E, S_copy); Mr = train(E, S_rev)
    print(f'{name + " alone":34s} copy shown {read(E, Mc, S_copy):.2f}  copy held lowercase {read(E, Mc, low):.2f} (among letters {read(E, Mc, low, low):.2f})  reverse shown {read(E, Mr, S_rev):.2f}  reverse held capitals {read(E, Mr, cap):.2f} (among capitals {read(E, Mr, cap, cap):.2f})   rank {rank}, copy spans {rc}, reverse spans {rr}')
    # the word as a lane beside the free rows, both learned together from nothing
    E = lanes(Ep, Wd)
    Mc = train(E, S_copy); Mr = train(E, S_rev)
    print(f'{name + " beside free rows":34s} copy shown {read(E, Mc, S_copy):.2f}  copy held lowercase {read(E, Mc, low):.2f} (among letters {read(E, Mc, low, low):.2f})  reverse shown {read(E, Mr, S_rev):.2f}  reverse held capitals {read(E, Mr, cap):.2f} (among capitals {read(E, Mr, cap, cap):.2f})')
    # the move already taken on the digits through the free rows, then the word lane added and the brackets shown
    Dp = Ep.shape[1]; E0 = lanes(Ep, np.zeros_like(Wd)) * np.sqrt(2) / np.sqrt(2)
    M0 = train(lanes(Ep, np.zeros_like(Wd)), dig)
    Mr2 = train(E, S_rev, M=M0.copy())
    print(f'{name + " added after digits":34s} reverse shown {read(E, Mr2, S_rev):.2f}  reverse held capitals {read(E, Mr2, cap):.2f} (among capitals {read(E, Mr2, cap, cap):.2f})')
