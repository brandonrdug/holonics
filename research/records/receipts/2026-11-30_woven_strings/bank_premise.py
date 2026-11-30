"""The premise of the circle bank, read before it is built: does a bank of free circles at the passage's periods carry a voice's period
through its own writes, where circles that keep their charge for under two samples (hers, CIRCLES_W127w.txt) do not? A ruler on the host.

python3 -I bank_premise.py PANEL_TSV            (BANK=primes in the environment for the prime bank; -I reads no environment, so run that one without it)
For each voice of the panel (label, the 1,000-sample prompt, the held continuation): a bank of circles, period P_k = 2^(5 + k/6) for
k = 0..23 (32 to 446 samples), each turning e^(2 pi i / P_k) a sample with keep 1 - 1/N_k, driven by the sample's level less the prompt's
mean: Q_k(t) = g_k Q_k(t-1) + (1 - |g_k|) x(t). The next level read as a least-squares sum of the circles' charges turned once (real and
imaginary parts) and the last four levels (the near string), fitted on the prompt alone. Then a free write of 3,200 samples: each sample
the readout's value plus a draw from the fit's own residual (the same seed for every bank), rounded to a level, and fed back. Read as
wave_kind.py reads a write: period strength (the best autocorrelation at lag 40 to 320, median over windows of 640) and its lag, the share
of steps of three levels or more, and the mean level. Banks: the near string alone; circles of group N = 1.6 (hers); N = P; N = 2P.
"""
import sys
import numpy as np

OCT = [0xC0, 0xC1] + list(range(0xF5, 0x100))
LEVEL = {o: i for i, o in enumerate(OCT)}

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

import os
# the periods: by the octave (2^(5 + k/6), k < 24) or primes spaced by a circle's own band (group 2P rings within about 1/(2 pi) of its
# period, so each prime is the first past the one before times 1 + 1/(2 pi)), from the passage's lowest period (41) to past its highest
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
P = primes_by_band(41, 320) if os.environ.get("BANK") == "primes" else 2.0 ** (5 + np.arange(24) / 6)
def bank(group):
    if group is None:
        return None
    N = group(P)
    keep = 1 - 1 / N
    return keep * np.exp(2j * np.pi / P)

def features(Q, hist):
    turned = Q * np.exp(2j * np.pi / P) if Q is not None else np.zeros(0)
    return np.concatenate([turned.real, turned.imag, hist, [1.0]])

def run(prompt, held, group, seed):
    g = bank(group)
    mean = prompt.mean()
    K = 0 if g is None else len(P)
    Q = np.zeros(K, complex)
    F, Y = [], []
    for t in range(len(prompt) - 1):
        if g is not None:
            Q = g * Q + (1 - np.abs(g)) * (prompt[t] - mean)
        hist = prompt[max(0, t - 3):t + 1][::-1] - mean
        hist = np.pad(hist, (0, 4 - len(hist)))
        if t >= 16:
            F.append(features(Q if g is not None else None, hist)); Y.append(prompt[t + 1] - mean)
    F, Y = np.array(F), np.array(Y)
    w, *_ = np.linalg.lstsq(F, Y, rcond=None)
    resid = Y - F @ w
    rng = np.random.default_rng(seed)
    x = list(prompt)
    out = []
    # the bank continues from the prompt's last state
    for _ in range(3200):
        hist = np.array(x[-4:][::-1]) - mean
        v = features(Q if g is not None else None, hist) @ w + mean + rng.choice(resid)
        s = float(np.clip(np.rint(v), 0, len(OCT) - 1))
        x.append(s); out.append(s)
        if g is not None:
            Q = g * Q + (1 - np.abs(g)) * (s - mean)
    return np.array(out)

banks = [("near string alone", None), ("circles of group 1.6 (hers)", lambda P: np.full_like(P, 1.6)), ("circles of group P", lambda P: P), ("circles of group 2P", lambda P: 2 * P)]
for line in open(sys.argv[1]):
    label, known, nxt = line.rstrip("\n").split("\t")
    prompt, held = lv(known), lv(nxt)[:3200]
    st, l, j, m = read(held)
    print(f"{label} held:  period strength {st:.2f} lag {l} steps3+ {j:.3f} mean level {m:.2f}")
    for name, grp in banks:
        w = run(prompt, held, grp, 7)
        st, l, j, m = read(w)
        print(f"{label} {name:28s} period strength {st:.2f} lag {l} steps3+ {j:.3f} mean level {m:.2f}")
