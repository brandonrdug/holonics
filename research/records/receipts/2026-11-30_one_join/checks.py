"""Host receipts for the record of November 30 on one join of strings, a shared clock and a bank founded by its own tension.
Synthetic material only (no passage of hers is read); seeded; python3 -I checks.py. Each part prints the guess it was fixed against.

A. A bank founded by one tension read. A synthetic voice (period 185 samples, six harmonics, 1% jitter, 13 levels like the sound
   codec's) is read by a near string (the next level as a least-squares sum of the last four, a Gaussian face of the residual's width)
   and by the lead's prime bank (41 to 307 samples, group 2P). The bank's columns enter the face's logits. Three foundings: at zero
   (the face is the near string's), one tension read (the covector q - p regressed on the bank's turned charges, its size by one line
   search on the prompt's code), and the tension read iterated to rest, each with free rows (a column a level) and through the level's
   chart (one column a circle's part, its logit shift (u - mid) a, shared by every level). Each writes 3,200 samples freely, fed back, read as
   wave_kind.py reads a write (median best autocorrelation at lag 40 to 320 over windows of 640, its lag, the share of steps >= 3).
B. Joins of strings. Rings of periods 5, 7, 8 and 9 point at an item of 64 symbols by a phase lobe on each ring, each string slipping
   to a wrong residue with probability 0.3. Joins: a mixture of faces; a product at grip one each; a product at grips N_eff/N, N_eff the
   participation ratio of the strings' Gram matrix (identical strings count once). Read: the mean code of the item over 4,000 trials,
   with the strings distinct and with one string copied N times.
C. A shared clock against a chained one. A copy of L places: a chained writer finds its place from its own last place (error a random
   walk of 0.15 a step), a clocked one from a shared clock (error 0.15 at each step, independent). A slip is an error past half a place.
D. A change of tempo on the bank. The voice and its copy at ratio k (the bank's mean neighbour ratio squared) drive the bank; the
   pattern of energy over its circles is compared at shifts of -3 to 3 circles.
"""
import math

import numpy as np

rng = np.random.default_rng(20261130)
LEVELS = 13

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
G = (1 - 1 / (2 * P)) * np.exp(2j * np.pi / P)

def voice(n, period, seed):
    r = np.random.default_rng(seed)
    amp = np.array([1.0, 0.7, 0.5, 0.35, 0.25, 0.15])
    ph = r.uniform(0, 2 * np.pi, 6)
    phase = np.cumsum(1.0 / (period * (1 + 0.01 * r.standard_normal(n))))
    x = sum(a * np.cos(2 * np.pi * (h + 1) * phase + p) for h, (a, p) in enumerate(zip(amp, ph)))
    x = (x - x.min()) / (x.max() - x.min())
    return np.clip(np.round(x * (LEVELS - 1) + 0.6 * r.standard_normal(n)), 0, LEVELS - 1)

def best_lag(x, lo=40, hi=320):
    x = x - x.mean()
    d = float((x * x).sum())
    if d == 0:
        return 0, 0.0
    r = [float((x[l:] * x[:-l]).sum()) / d * len(x) / (len(x) - l) for l in range(lo, hi + 1)]
    k = int(np.argmax(r))
    return lo + k, r[k]

def read(w):
    ls, ss = [], []
    for s in range(0, len(w) - 640 + 1, 320):
        l, st = best_lag(w[s:s + 640])
        ls.append(l); ss.append(st)
    return float(np.median(ss)), int(np.median(ls)), float((np.abs(np.diff(w)) >= 3).mean())

def part_a(period=185.0, seed=11, voice_seed=7):
    x = voice(1000 + 3200, period, voice_seed)
    prompt, held = x[:1000], x[1000:]
    mu = prompt.mean()
    # the near string: next level from the last four
    H = np.stack([prompt[3 - i:len(prompt) - 1 - i] for i in range(4)] + [np.ones(len(prompt) - 4)], 1)
    y = prompt[4:]
    c, *_ = np.linalg.lstsq(H, y, rcond=None)
    sig = float(np.std(y - H @ c))
    U = np.arange(LEVELS)

    def charges(seq):
        Q, out = np.zeros(len(P), complex), []
        for v in seq:
            Q = G * Q + (1 - np.abs(G)) * (v - mu)
            out.append(G * Q)
        return np.array(out)

    Qp = charges(prompt)[3:-1]
    F = np.concatenate([Qp.real, Qp.imag], 1)
    F = F / (F.std(0) + 1e-12)
    scale = Qp.real.std(0), Qp.imag.std(0)
    base = -((U[None, :] - (H @ c)[:, None]) ** 2) / (2 * sig * sig)

    def face(W, Fm, b):
        z = b + Fm @ W
        z -= z.max(1, keepdims=True)
        p = np.exp(z)
        return p / p.sum(1, keepdims=True)

    def code(W):
        p = face(W, F, base)
        return float(-np.log2(p[np.arange(len(y)), y.astype(int)]).mean())

    onehot = np.eye(LEVELS)[y.astype(int)]

    def tension_step(W):
        g = onehot - face(W, F, base)
        B, *_ = np.linalg.lstsq(F, g, rcond=None)
        al = [2.0 ** k for k in range(-4, 7)]
        best = min(al, key=lambda a: code(W + a * B))
        return W + best * B

    # the bank read through the level's chart: one column a circle's part, the logit's shift (u - mid) a, shared by every level
    mid = (LEVELS - 1) / 2
    Uc = (U - mid)[None, :]

    def chart(a):
        return a[:, None] * Uc

    def chart_step(a):
        p = face(chart(a), F, base)
        s = y - p @ U
        b, *_ = np.linalg.lstsq(F, s, rcond=None)
        al = [2.0 ** k for k in range(-8, 5)]
        best = min(al, key=lambda t: code(chart(a + t * b)))
        return a + best * b

    a1 = chart_step(np.zeros(F.shape[1]))
    ar = a1
    for _ in range(30):
        ar = chart_step(ar)
    W0 = np.zeros((F.shape[1], LEVELS))
    W1 = tension_step(W0)
    Wr = W1
    for _ in range(30):
        Wr = tension_step(Wr)

    def write(W, seed):
        r = np.random.default_rng(seed)
        seq = list(prompt)
        Q = np.zeros(len(P), complex)
        for v in prompt:
            Q = G * Q + (1 - np.abs(G)) * (v - mu)
        out = []
        for _ in range(3200):
            h = np.array([seq[-1 - i] for i in range(4)] + [1.0])
            b = -((U - h @ c) ** 2) / (2 * sig * sig)
            T = G * Q
            f = np.concatenate([T.real / (scale[0] + 1e-12), T.imag / (scale[1] + 1e-12)])
            z = b + f @ W
            p = np.exp(z - z.max()); p /= p.sum()
            v = float(r.choice(LEVELS, p=p))
            seq.append(v); out.append(v)
            Q = G * Q + (1 - np.abs(G)) * (v - mu)
        return np.array(out)

    print(f"A. a bank founded by one tension read (synthetic voice, period {period:g})")
    print(f"   bank periods {P.astype(int).tolist()}")
    print(f"   held continuation: period strength {read(held)[0]:.2f} at lag {read(held)[1]}, steps>=3 {read(held)[2]:.3f}")
    for name, W in (("founded at zero", W0), ("free rows, one read", W1), ("free rows, to rest", Wr),
                    ("chart, one read", chart(a1)), ("chart, to rest", chart(ar))):
        s, l, st = read(write(W, seed))
        print(f"   {name:20s} prompt code {code(W):.3f} bits a sample; free write: strength {s:.2f} at lag {l}, steps>=3 {st:.3f}")
    print("   guess (0.6, fixed before the run on the free rows): at zero the write loses the period; one tension read carries it within a")
    print("   tenth (lag 167 to 203) at strength >= 0.5. The chart rows were added after it missed, and carry no fixed guess.")

def part_b():
    S, rings, slip, trials = 64, [5, 7, 8, 9], 0.3, 4000
    kappa = 3.0
    res = np.array([[u % m for m in rings] for u in range(S)])

    def lobe(k, r):
        z = kappa * np.cos(2 * np.pi * (res[:, k] - r) / rings[k])
        z -= z.max()
        p = np.exp(z)
        return p / p.sum()

    def join(faces, how):
        L = np.log(np.stack(faces))
        if how == "mixture":
            q = np.stack(faces).mean(0)
        else:
            if how == "grip one":
                w = np.ones(len(faces))
            else:
                C = L - L.mean(1, keepdims=True)
                C = C / np.linalg.norm(C, axis=1, keepdims=True)
                lam = np.linalg.eigvalsh(C @ C.T).clip(0)
                neff = lam.sum() ** 2 / (lam ** 2).sum()
                w = np.full(len(faces), neff / len(faces))
            z = w @ L
            z -= z.max()
            q = np.exp(z); q /= q.sum()
        return q

    print("B. joins of strings (64 symbols; rings 5, 7, 8, 9; slip 0.3): mean code of the item, bits")
    for case in ("distinct rings", "one ring (5) copied 4 times"):
        out = {}
        for how in ("mixture", "grip one", "grips N_eff/N"):
            tot = 0.0
            for t in range(trials):
                u = int(rng.integers(S))
                faces = []
                draws = {}
                for k in (range(4) if case == "distinct rings" else [0, 0, 0, 0]):
                    if k not in draws or case == "distinct rings":
                        r = res[u, k] if rng.random() > slip else int(rng.integers(rings[k]))
                        draws[k] = r
                    faces.append(lobe(k, draws[k]))
                q = join(faces, how)
                tot += -np.log2(max(q[u], 1e-300))
            out[how] = tot / trials
        print(f"   {case:28s} " + "  ".join(f"{h} {v:.3f}" for h, v in out.items()))
    print("   guess (0.7): copied strings at grip one cost more than at N_eff/N (a temperature of 1/N on one string); distinct strings")
    print("   at N_eff/N keep most of grip one's gain over the mixture")

def part_c():
    print("C. a shared clock against a chained one (error 0.15 a place; a slip past half a place)")
    sd, trials = 0.15, 20000
    for L in (10, 20, 40, 80):
        e = rng.standard_normal((trials, L)) * sd
        chain = np.cumsum(e, 1)
        whole_chain = float((np.abs(chain) < 0.5).all(1).mean())
        whole_clock = float((np.abs(e) < 0.5).all(1).mean())
        stop_chain = float(np.abs(chain[:, -1]).mean())
        stop_clock = float(np.abs(e[:, -1]).mean())
        print(f"   L={L:3d} written whole: chained {whole_chain:.3f}, clocked {whole_clock:.3f}; stop's mean miss: chained {stop_chain:.2f}, clocked {stop_clock:.2f}")
    e = rng.standard_normal((trials, 80)) * sd
    chain = np.cumsum(e, 1)
    first = np.where((np.abs(chain) >= 0.5).any(1), np.argmax(np.abs(chain) >= 0.5, 1), -1)
    alive = np.array([(first >= n).sum() + (first < 0).sum() for n in range(80)])
    hits = np.array([(first == n).sum() for n in range(80)])
    hz = [hits[a:b].sum() / max(alive[a:b].sum(), 1) for a, b in ((0, 10), (10, 20), (20, 40), (40, 80))]
    print("   chained first-slip hazard a place, offsets 0-9, 10-19, 20-39, 40-79: " + ", ".join(f"{h:.4f}" for h in hz))
    print("   clocked hazard a place at every offset: {:.5f}".format(2 * (1 - 0.5 * (1 + math.erf(0.5 / sd / math.sqrt(2))))))
    print("   guess (0.9, the record of the orchestration's √n law): the chained hazard rises with the offset, the clocked one stands flat")

def part_d():
    r = float(np.exp(np.mean(np.diff(np.log(P)))))
    k = r * r
    def pattern(period):
        x = voice(6000, period, 7)
        x = x - x.mean()
        Q, E = np.zeros(len(P), complex), np.zeros(len(P))
        for t, v in enumerate(x):
            Q = G * Q + (1 - np.abs(G)) * v
            if t >= 1000:
                E += np.abs(Q) ** 2
        return np.log(E)
    a, b = pattern(185.0), pattern(185.0 / k)
    print(f"D. a change of tempo on the bank: ratio k = {k:.3f} (two circles), periods 185 and {185 / k:.1f}")
    cs = {}
    for s in range(-3, 4):
        i = np.arange(len(P))
        m = (i + s >= 0) & (i + s < len(P))
        cs[s] = float(np.corrcoef(a[i[m] + s] if s >= 0 else a[i[m] + s], b[i[m]])[0, 1]) if m.sum() > 3 else float('nan')
    print("   correlation of the copy's energy pattern with the voice's shifted by s circles: " + ", ".join(f"{s:+d}: {c:.2f}" for s, c in cs.items()))
    print("   guess (0.6, the cone record's 7): the best shift is the tempo's, and it correlates at least twice as well as no shift")

if __name__ == "__main__":
    part_a(); print(); part_a(97.0, 12, 8); print(); part_a(263.0, 13, 9); print(); part_b(); print(); part_c(); print(); part_d()
