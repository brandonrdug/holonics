"""The interference decode's premise, read before it is built: on the prime bank's turned charges, does a write whose probability is the
energy of superposed amplitudes (q(u) = |<v_u, Phi>|^2 / sum_v |<v_v, Phi>|^2, the Born split) carry a voice's period and add no static,
where a write of the same features through a softmax of their real projections (her face's form, log-linear) does not? A ruler on the
host: the bank as bank_premise.py's prime bank (group 2P), driven by the sample's level less the prompt's mean; each form's per-level
weights fitted by ascent of the prompt's own log-likelihood (complex for the energy, real on the real and imaginary parts for the softmax);
then a free write of 3,200 samples drawn from each form's own face and fed back; read as wave_kind.py reads a write.

python3 -I interference_premise.py PANEL_TSV
"""
import sys
import numpy as np

OCT = [0xC0, 0xC1] + list(range(0xF5, 0x100))
LEVEL = {o: i for i, o in enumerate(OCT)}
A = len(OCT)

def lv(h):
    return np.array([LEVEL.get(o, 6) for o in bytes.fromhex(h[4:])], np.float64)

def best_lag(x, lo=40, hi=320):
    x = x - x.mean()
    d = float((x * x).sum())
    if d == 0 or len(x) < 2 * hi:
        return 0, 0.0
    r = [float((x[l:] * x[:-l]).sum()) / d * len(x) / (len(x) - l) for l in range(lo, hi + 1)]
    k = int(np.argmax(r))
    return lo + k, r[k]

def read(w):
    ls, ss = [], []
    for s in range(0, len(w) - 640 + 1, 320):
        l, st = best_lag(w[s:s + 640])
        ls.append(l); ss.append(st)
    steps = np.abs(np.diff(w))
    return np.median(ss), int(np.median(ls)), float((steps >= 3).mean()), float(w.mean())

def primes_by_band(lo, hi):
    def prime(n):
        return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))
    out, p = [], lo
    while p <= hi:
        while not prime(p):
            p += 1
        out.append(p)
        p = int(np.ceil(p * (1 + 1 / (2 * np.pi))))
    return np.array(out, np.float64)

P = primes_by_band(41, 320)
g = (1 - 1 / (2 * P)) * np.exp(2j * np.pi / P)

def features(Q, last):
    # the turned charges, a constant, and the last sample's level as a one-hot amplitude (the near string, at the reference phase)
    near = np.zeros(A); near[int(last)] = 1.0
    return np.concatenate([Q * np.exp(2j * np.pi / P), [1.0], near]).astype(complex)

def states(x, mean):
    Q = np.zeros(len(P), complex)
    F = []
    for t in range(len(x) - 1):
        Q = g * Q + (1 - np.abs(g)) * (x[t] - mean)
        F.append(features(Q, x[t]))
    return np.array(F), x[1:].astype(int)

def fit_energy(F, Y, iters=600, lr=0.05, seed=3):
    rng = np.random.default_rng(seed)
    V = (rng.standard_normal((A, F.shape[1])) + 1j * rng.standard_normal((A, F.shape[1]))) * 0.1
    for it in range(iters):
        amp = F @ V.conj().T                      # [n][A] <v_u, Phi>
        e = np.abs(amp) ** 2 + 1e-9
        q = e / e.sum(1, keepdims=True)
        # d(-log q_y)/dV_u = -(2/e_y) [u=y] amp_y^* ... gradient of log energy ratio
        G = np.zeros_like(V)
        n = len(Y)
        coef = -q / e                             # from -log sum: d/dV_u of log Z = (2 amp_u Phi^*... ) / Z
        # d log q_y / d conj(V_u) = amp_u^... use Wirtinger: d|<v,Phi>|^2 / d conj(v) = Phi conj? (amp = Phi . conj(v)) -> d amp/d conj(v) = Phi, d conj(amp)/d conj(v)=0
        # d|amp|^2/d conj(v) = conj(amp) * Phi
        w = -q / e * 0 + 0
        dlog = (np.eye(A)[Y] / e) - (1.0 / e.sum(1, keepdims=True))   # [n][A]: d log q_y / d e_u
        G = (dlog * np.conj(amp)).T @ F / n       # [A][feat]
        V = V + lr * G / max(1e-12, np.abs(G).max())
    return V

def fit_softmax(F, Y, iters=600, lr=0.05):
    R = np.concatenate([F.real, F.imag], 1)
    W = np.zeros((A, R.shape[1]))
    for it in range(iters):
        z = R @ W.T
        z -= z.max(1, keepdims=True)
        q = np.exp(z); q /= q.sum(1, keepdims=True)
        G = (np.eye(A)[Y] - q).T @ R / len(Y)
        W = W + lr * G / max(1e-12, np.abs(G).max())
    return W

def write(face, x0, mean, seed=7):
    rng = np.random.default_rng(seed)
    Q = np.zeros(len(P), complex)
    for t in range(len(x0) - 1):
        Q = g * Q + (1 - np.abs(g)) * (x0[t] - mean)
    last = x0[-1]
    Q = g * Q + (1 - np.abs(g)) * (last - mean)
    out = []
    for _ in range(3200):
        q = face(features(Q, last))
        s = rng.choice(A, p=q)
        out.append(s)
        Q = g * Q + (1 - np.abs(g)) * (s - mean)
        last = s
    return np.array(out, np.float64)

for line in open(sys.argv[1]):
    label, known, nxt = line.rstrip("\n").split("\t")
    prompt, held = lv(known), lv(nxt)[:3200]
    mean = prompt.mean()
    F, Y = states(prompt, mean)
    F, Y = F[16:], Y[16:]
    V = fit_energy(F, Y)
    W = fit_softmax(F, Y)
    def energy_face(phi):
        e = np.abs(phi @ V.conj().T) ** 2 + 1e-9
        return e / e.sum()
    def soft_face(phi):
        z = np.concatenate([phi.real, phi.imag]) @ W.T
        z -= z.max(); q = np.exp(z); return q / q.sum()
    def code(face):
        return float(np.mean([-np.log2(face(f)[y]) for f, y in zip(F, Y)]))
    st, l, j, m = read(held)
    print(f"{label} held:     period strength {st:.2f} lag {l} steps3+ {j:.3f} mean level {m:.2f}")
    for name, face in (("energy (Born)", energy_face), ("softmax", soft_face)):
        st, l, j, m = read(write(face, prompt, mean))
        print(f"{label} {name:14s} prompt code {code(face):.3f} bits; free write: period strength {st:.2f} lag {l} steps3+ {j:.3f} mean level {m:.2f}")
