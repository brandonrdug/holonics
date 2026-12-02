"""The meet of her face and the fovea's face (the lead's follow-up of December 2): the precision-weighted log-pool of the closure
record's §2, its covector with the precisions held (M1) and through them (M2), the spread it is weighed by (M3), and what a store's
standing spread reads at a fixed rate (M4). Guesses fixed in GUESSES.md at 05:56Z, before this file was written. Synthetic only; no
state of the machine is read.

Her face `p = softmax(z)`; the fovea's face `f = sum_k F_k`, `F_k = pi_k g_k`, `pi = softmax(theta)` over its kinds, each kind a
pointer `g_k` with a floor. The meet is `log m = alpha log p + beta log f - log Z`, `alpha = H_f/(H_p + H_f)`, `beta = 1 - alpha`
(weights `1/H`, entropies in nats). The comparison is `-log m(x)`.
"""

import numpy as np


def softmax(v):
    e = np.exp(v - v.max())
    return e / e.sum()


def ent(q):
    return float(-(q * np.log(q)).sum())


def faces(z, theta, g):
    p = softmax(z)
    pi = softmax(theta)
    F = pi[:, None] * g
    return p, pi, F, F.sum(0)


def meet(p, f, alpha):
    return softmax(alpha * np.log(p) + (1 - alpha) * np.log(f))


def code(z, theta, g, x, alpha=None):
    p, _, _, f = faces(z, theta, g)
    if alpha is None:
        hp, hf = ent(p), ent(f)
        alpha = hf / (hp + hf)
    return -np.log(meet(p, f, alpha)[x])


def covectors(z, theta, g, x):
    p, pi, F, f = faces(z, theta, g)
    hp, hf = ent(p), ent(f)
    s = hp + hf
    alpha, beta = hf / s, hp / s
    m = meet(p, f, alpha)
    ex = np.zeros_like(p)
    ex[x] = 1.0
    dz_held = alpha * (m - ex)
    dth_held = beta * ((m - ex)[None, :] * F / f[None, :]).sum(1)
    ell = np.log(p) - np.log(f)
    dz_full = dz_held + (m @ ell - ell[x]) * (alpha * beta / hp) * p * (np.log(p) + hp)
    return alpha, dz_held, dth_held, dz_full


def central(fn, v, h=1e-6):
    out = np.zeros_like(v)
    for j in range(len(v)):
        a, b = v.copy(), v.copy()
        a[j] += h
        b[j] -= h
        out[j] = (fn(a) - fn(b)) / (2 * h)
    return out


def m1_m2(places=20, V=24, K=5, seed=3):
    rng = np.random.default_rng(seed)
    worst_held, worst_full = 0.0, 0.0
    for _ in range(places):
        z = rng.normal(0, 2, V)
        theta = rng.normal(0, 1.5, K)
        g = np.full((K, V), 0.02 / (V - 1))
        g[np.arange(K), rng.integers(0, V, K)] = 0.98
        x = int(rng.integers(0, V))
        alpha, dz_h, dth_h, dz_f = covectors(z, theta, g, x)
        nz_h = central(lambda v: code(v, theta, g, x, alpha), z)
        nth_h = central(lambda v: code(z, v, g, x, alpha), theta)
        nz_f = central(lambda v: code(v, theta, g, x), z)
        rel = lambda a, b: float(np.abs(a - b).max() / max(np.abs(b).max(), 1e-12))
        worst_held = max(worst_held, rel(dz_h, nz_h), rel(dth_h, nth_h))
        worst_full = max(worst_full, rel(dz_f, nz_f))
    return worst_held, worst_full


def m3(V=64, ref=0.2, sharp=0.99, right=0.8):
    bits = 1 / np.log(2)
    p = np.full(V, (1 - ref) / (V - 1))
    p[0] = ref
    f_right = np.full(V, (1 - sharp) / (V - 1))
    f_right[0] = sharp
    f_wrong = np.full(V, (1 - sharp) / (V - 1))
    f_wrong[1] = sharp
    rows = [(right, f_right), (1 - right, f_wrong)]
    hp = ent(p)
    hf = sum(w * ent(f) for w, f in rows)
    face_alone = -np.log(p[0]) * bits
    fovea_alone = sum(-w * np.log(f[0]) for w, f in rows) * bits
    # weights 1/H, read at each row
    inv_h = sum(-w * np.log(meet(p, f, ent(f) / (hp + ent(f)))[0]) for w, f in rows) * bits
    # weights 1/(tau H): tau a receiver's realized code over its entropy, the steady state of a store charged at its rows
    tau_p = -np.log(p[0]) / hp
    tau_f = sum(-w * np.log(f[0]) for w, f in rows) / hf
    def calibrated(f):
        wp, wf = 1 / (tau_p * hp), 1 / (tau_f * ent(f))
        return meet(p, f, wp / (wp + wf))
    cal = sum(-w * np.log(calibrated(f)[0]) for w, f in rows) * bits
    vals = {"face_alone": face_alone, "fovea_alone": fovea_alone, "meet_1/H": inv_h, "meet_1/(tau H)": cal, "tau_face": tau_p,
            "tau_fovea": tau_f, "H_face_bits": hp * bits, "H_fovea_bits": hf * bits}
    return {k: round(float(v), 3) for k, v in vals.items()}


def m4(eta=2.0 ** -4, chains=4000, seed=5):
    rng = np.random.default_rng(seed)
    out = {}
    for ps in (0.5, 0.9, 0.99):
        lam = ps * (1 - ps)
        steps = int(12 / (eta * lam)) + 2000
        b = np.full(chains, np.log(ps / (1 - ps)))
        for _ in range(steps):
            y = rng.random(chains) < ps
            b += eta * (y - 1 / (1 + np.exp(-b)))
        out[ps] = round(float(b.var() / (eta / 2)), 3)
    return out


if __name__ == "__main__":
    held, full = m1_m2()
    print("M1 held precisions: worst relative gap", f"{held:.2e}")
    print("M2 through the precisions: worst relative gap", f"{full:.2e}")
    print("M3", m3())
    print("M4 standing spread over eta/2", m4())
