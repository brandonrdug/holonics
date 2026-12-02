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


def switched(p, f, rho):
    """The series meet averaged over whether the fovea applies, prior rho: [(1 - rho) p + rho Z m_s] / [(1 - rho) + rho Z]."""
    A = len(p)
    Z = float((p * f * A).sum())
    ms = p * f * A / Z
    return ((1 - rho) * p + rho * Z * ms) / ((1 - rho) + rho * Z)


def m5(V=64, seed=7):
    rng = np.random.default_rng(seed)
    bits = 1 / np.log(2)
    u = np.full(V, 1.0 / V)
    worst = 0.0
    for _ in range(50):
        p = softmax(rng.normal(0, 2, V))
        f = softmax(rng.normal(0, 3, V))
        rho = float(rng.random())
        fp = (1 - rho) * u + rho * f
        series = p * fp / (p * fp).sum()
        worst = max(worst, float(np.abs(switched(p, f, rho) - series).max()))
    # region W: her face writes the reference, the fovea is broad over four other symbols with a small no-source share
    pw = np.full(V, 0.2 / (V - 1))
    pw[0] = 0.8
    gw = np.zeros(V)
    gw[1:5] = 0.25
    fw = 0.95 * gw + 0.05 * u
    rows_w = [(1.0, pw, fw)]
    # region R: her face is broad over 26 symbols, the fovea points at the reference on 85% of rows and at another on the rest
    pr = np.zeros(V)
    pr[:26] = 0.81 / 25
    pr[0] = 0.19
    pr = 0.97 * pr + 0.03 * u
    def pointer(at):
        g = np.zeros(V)
        g[at] = 1.0
        return 0.9 * g + 0.1 * u
    rows_r = [(0.85, pr, pointer(0))] + [(0.15 / 25, pr, pointer(k)) for k in range(1, 26)]
    out = {"identity_worst_gap": float(f"{worst:.1e}")}
    for name, rows in (("W", rows_w), ("R", rows_r)):
        rho = 0.5
        for _ in range(2000):
            rho = sum(w * rho * f[0] * V / ((1 - rho) + rho * f[0] * V) for w, _, f in rows)
        face = sum(-w * np.log(p[0]) for w, p, _ in rows) * bits
        series = sum(-w * np.log(switched(p, f, 1.0)[0]) for w, p, f in rows) * bits
        sw = sum(-w * np.log(switched(p, f, rho)[0]) for w, p, f in rows) * bits
        out[name] = {"rho": round(float(rho), 4), "face_alone": round(float(face), 3), "series": round(float(series), 3),
                     "switched": round(float(sw), 3)}
    return out


def switch_terms(p, f, rho, x):
    """The switched meet's prior weight on the series, pi, its responsibility r at x, and m(x)."""
    A = len(p)
    Z = float((p * f * A).sum())
    pi = rho * Z / ((1 - rho) + rho * Z)
    ms_x = p[x] * f[x] * A / Z
    m_x = (1 - pi) * p[x] + pi * ms_x
    return pi, pi * ms_x / m_x, m_x


def m6(V=64, seed=11):
    rng = np.random.default_rng(seed)
    bits = 1 / np.log(2)
    u = np.full(V, 1.0 / V)
    worst = 0.0
    for _ in range(50):
        p = softmax(rng.normal(0, 2, V))
        f = softmax(rng.normal(0, 3, V))
        s = float(rng.normal())
        x = int(rng.integers(0, V))
        code_s = lambda v: -np.log(switch_terms(p, f, 1 / (1 + np.exp(-v)), x)[2])
        h = 1e-6
        num = (code_s(s + h) - code_s(s - h)) / (2 * h)
        pi, r, _ = switch_terms(p, f, 1 / (1 + np.exp(-s)), x)
        worst = max(worst, abs(num - (pi - r)) / max(abs(pi - r), 1e-12))
    # M6b: her face 0.6 on the reference (0), 0.3 on another capital (1); the fovea 0.6 on that capital, 0.15 on the reference
    p = np.full(V, 0.1 / (V - 2))
    p[0], p[1] = 0.6, 0.3
    g = np.zeros(V)
    g[1], g[0], g[2], g[3] = 0.6, 0.15, 0.15, 0.10
    f = 0.95 * g + 0.05 * u
    rho_own, s_joint = 0.5, 0.0
    for _ in range(5000):
        rho_own = rho_own * f[0] * V / ((1 - rho_own) + rho_own * f[0] * V)
        # the joint code descends rho's logit by its covector pi - r (M6a). The first run set rho to r, which is EM's M-step only
        # where Z = 1: the series' prior weight is pi = rho Z / ((1 - rho) + rho Z), not rho.
        pi, r, _ = switch_terms(p, f, 1 / (1 + np.exp(-s_joint)), 0)
        s_joint -= 0.5 * (pi - r)
    rho_joint = 1 / (1 + np.exp(-s_joint))
    face = -np.log(p[0]) * bits
    joint = -np.log(switch_terms(p, f, rho_joint, 0)[2]) * bits
    series = -np.log(switch_terms(p, f, 1.0, 0)[2]) * bits
    # M6c: her face writes the reference at 0.95 and the fovea points at it with 0.6 of its mass
    pc = np.full(V, 0.05 / (V - 1))
    pc[0] = 0.95
    fc = 0.4 * u.copy()
    fc[0] += 0.6
    pi, r, _ = switch_terms(pc, fc, 0.5, 0)
    gate = 0.5
    mix_x = (1 - gate) * pc[0] + gate * fc[0]
    return {"M6a_worst_gap": float(f"{worst:.1e}"), "M6b": {"rho_own_code": round(float(rho_own), 4),
            "rho_joint_code": round(float(rho_joint), 4), "face_alone": round(float(face), 3), "series": round(float(series), 3),
            "joint_switch": round(float(joint), 3)},
            "M6c": {"switch_covector_pi_minus_r": round(float(pi - r), 5),
                    "mixture_gate_covector": round(float((fc[0] - pc[0]) / mix_x), 4)}}


def switched_code(z, theta, g, rho, x):
    """-log m(x) of the switched series: her face softmax(z), the fovea's face sum_k softmax(theta)_k g_k."""
    p = softmax(z)
    pi_k = softmax(theta)
    f = pi_k @ g
    A = len(p)
    Z = float((p * f * A).sum())
    return -(np.log(p[x]) + np.log((1 - rho) + rho * f[x] * A) - np.log((1 - rho) + rho * Z))


def m7(places=50, V=24, K=5, seed=13):
    rng = np.random.default_rng(seed)
    worst_face, worst_kinds = 0.0, 0.0
    for _ in range(places):
        z = rng.normal(0, 2, V)
        theta = rng.normal(0, 1.5, K)
        g = np.full((K, V), 0.02 / (V - 1))
        g[np.arange(K), rng.integers(0, V, K)] = 0.98
        g[-1] = 1.0 / V  # the no-source kind spreads over the alphabet
        rho = float(rng.random())
        x = int(rng.integers(0, V))
        p = softmax(z)
        pi_k = softmax(theta)
        F = pi_k[:, None] * g
        f = F.sum(0)
        A = V
        Z = float((p * f * A).sum())
        pi = rho * Z / ((1 - rho) + rho * Z)
        ms = p * f * A / Z
        m = (1 - pi) * p + pi * ms
        r = pi * ms[x] / m[x]
        ex = np.zeros(V)
        ex[x] = 1.0
        dz = m - ex
        dth = pi * ((ms[None, :] * F / f[None, :]).sum(1) - pi_k) - r * (F[:, x] / f[x] - pi_k)
        nz = central(lambda v: switched_code(v, theta, g, rho, x), z)
        nth = central(lambda v: switched_code(z, v, g, rho, x), theta)
        rel = lambda a, b: float(np.abs(a - b).max() / max(np.abs(b).max(), 1e-12))
        worst_face = max(worst_face, rel(dz, nz))
        worst_kinds = max(worst_kinds, rel(dth, nth))
    return {"M7a_face_worst_gap": float(f"{worst_face:.1e}"), "M7b_kinds_worst_gap": float(f"{worst_kinds:.1e}")}


def logit(q):
    return float(np.log(q / (1 - q)))


def running_act(p_items, f_items, rho0, refs, rng=None):
    """The switch's posterior run along one act: founded at rho0, each written item charges it by log(m_s(x)/p(x)).
    With rng the item is drawn from the running mixture (a free write), otherwise refs[i] is written (teacher-forced).
    Returns the bits a place of the references and the switch before each item."""
    lr, bits, rhos = logit(rho0), [], []
    for p, f, ref in zip(p_items, f_items, refs):
        A = len(p)
        rho = 1 / (1 + np.exp(-lr))
        Z = float((p * f * A).sum())
        ms = p * f * A / Z
        pi = rho * Z / ((1 - rho) + rho * Z)
        m = (1 - pi) * p + pi * ms
        x = ref if rng is None else int(rng.choice(A, p=m / m.sum()))
        bits.append(-np.log2(m[ref]))
        rhos.append(rho)
        lr += float(np.log(ms[x] / p[x]))
    rhos.append(1 / (1 + np.exp(-lr)))
    return bits, rhos


def m8(V=96, seed=17):
    rng = np.random.default_rng(seed)
    # M8a: the step is the item's news ratio, and the next switch is the responsibility read back in the switch's units
    worst = 0.0
    for _ in range(50):
        p = softmax(rng.normal(0, 2, V))
        f = softmax(rng.normal(0, 3, V))
        rho = float(rng.uniform(0.01, 0.99))
        x = int(rng.integers(0, V))
        Z = float((p * f * V).sum())
        ms = p * f * V / Z
        pi = rho * Z / ((1 - rho) + rho * Z)
        r = pi * ms[x] / (((1 - pi) * p + pi * ms)[x])
        step = float(np.log(ms[x] / p[x]))
        worst = max(worst, abs((logit(rho) + step) - (logit(r) - np.log(Z))))
    # M8b: an act shaped like a lowercase reversal; remainders spread evenly over the other symbols
    def face(on, share):
        q = np.full(V, (1 - share) / (V - 1))
        q[on] = share
        return q
    p_items = [face(0, 0.05)] * 6
    f_items = [face(0, 0.6)] * 3 + [face(0, 0.997)] * 3
    run, _ = running_act(p_items, f_items, 0.09, [0] * 6)
    held = []
    for p, f in zip(p_items, f_items):
        held.append(-np.log2(switched(p, f, 0.09)[0]))
    b = {"running_1to3": round(float(np.mean(run[:3])), 3), "running_4to6": round(float(np.mean(run[3:])), 3),
         "held_1to3": round(float(np.mean(held[:3])), 3), "held_4to6": round(float(np.mean(held[3:])), 3)}
    # M8c: each regime's own draws confirm it (the expected steps are -D(p||m_s) and D(m_s||p))
    signs = 0
    for _ in range(50):
        p = softmax(rng.normal(0, 2, V))
        f = softmax(rng.normal(0, 3, V))
        ms = p * f / (p * f).sum()
        down = float((p * np.log(ms / p)).sum())
        up = float((ms * np.log(ms / p)).sum())
        signs += (down <= 0) and (up >= 0)
    # a confidently wrong fovea: 0.9 on symbol 1, which her face gives 0.05; her face 0.6 on the reference 0
    pw = np.full(V, 0.35 / (V - 2))
    pw[0], pw[1] = 0.6, 0.05
    fw = face(1, 0.9)
    _, forced = running_act([pw] * 6, [fw] * 6, 0.5, [0] * 6)
    acts, opened = 1000, 0
    for _ in range(acts):
        _, rhos = running_act([pw] * 6, [fw] * 6, 0.5, [0] * 6, rng)
        opened += rhos[5] > 0.9
    c = {"signs_held": f"{signs} of 50", "forced_rho_after_item_2": float(f"{forced[2]:.2e}"),
         "free_locked_open": f"{opened} of {acts}"}
    return {"M8a_worst_gap": float(f"{worst:.1e}"), "M8b_bits_a_place": b, "M8c": c}


def m9(V=96, acts=20000, seed=19):
    """A free write at the field's own temperature equals the reference row with probability 2^(-c), c its teacher-forced code."""
    rng = np.random.default_rng(seed)
    def q(share):  # the reference is symbol 0, the remainder spread evenly
        return np.r_[share, np.full(V - 1, (1 - share) / (V - 1))]
    p_items = [q(0.05)] * 6
    f_items = [q(0.6)] * 3 + [q(0.997)] * 3
    forced, _ = running_act(p_items, f_items, 0.09, [0] * 6)
    expect = 2.0 ** (-float(np.sum(forced)))
    whole = 0
    for _ in range(acts):
        lr, ok = logit(0.09), True
        for p, f in zip(p_items, f_items):
            rho = 1 / (1 + np.exp(-lr))
            Z = float((p * f * V).sum())
            ms = p * f * V / Z
            pi = rho * Z / ((1 - rho) + rho * Z)
            m = (1 - pi) * p + pi * ms
            x = int(rng.choice(V, p=m / m.sum()))
            ok = ok and x == 0
            lr += float(np.log(ms[x] / p[x]))
        whole += ok
    share = whole / acts
    se = float(np.sqrt(expect * (1 - expect) / acts))
    return {"row_code_bits": round(float(np.sum(forced)), 3), "expected_share": round(expect, 4),
            "written_whole_share": round(share, 4), "gap_in_standard_errors": round((share - expect) / se, 2)}


if __name__ == "__main__":
    held, full = m1_m2()
    print("M1 held precisions: worst relative gap", f"{held:.2e}")
    print("M2 through the precisions: worst relative gap", f"{full:.2e}")
    print("M3", m3())
    print("M4 standing spread over eta/2", m4())
    print("M5", m5())
    print("M6", m6())
    print("M7", m7())
    print("M8", m8())
    print("M9", m9())
