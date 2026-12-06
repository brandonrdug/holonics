#!/usr/bin/env python3
"""The leak a tick from the store's own readings (record of December 6, the lead's two misses, part 1). No inputs.

One exponent read by S streams a tick, n ticks a lap; each reading is the collision step's pseudo-observation of the target
(mass m0, charge m0*y, y = target + noise); the store keeps M <- lam*M + sum m0, P <- lam*P + sum m0*y, theta = P/M.
The target walks with diffusion q a tick. Checks:
  A  the tracking error is least at the leak the law gives, (1 - lam)^2/lam = mbar*q (mbar = S*m0 a tick);
  B  the excess heat r = H_between/H_within - 1 of consecutive laps' barycentres recovers mbar*q = 3r/n^2 with no knowledge of q
     (3, not 2: a lap's barycentre is the mean of the target over the lap, and adjacent means of a walk differ by 2qn/3);
  C  with readings correlated along each stream, the within-lap heat (stream groups) carries the noise unit, and the law holds
     with the information a tick divided by that unit; the uncorrected excess heat overstates the drift;
  D  a target on a trend (counts growing from nothing): consecutive excess moves correlate at 1 (a walk gives 1/4), the excess
     heat gives mbar*v^2 = 2r/n^3, and the error is least at memory L^3 = 1/(4 mbar v^2), that is L = n/(2 r^(1/3)).
Floats are the ruler's."""
import numpy as np

rng = np.random.default_rng(20261206)
S, n, J, m0 = 64, 64, 8, 1.0

def run(q, lam, laps, rho=0.0, keep_laps=False, v=0.0):
    T = n * laps
    th_star = np.cumsum(rng.normal(0, np.sqrt(q), T)) + v * np.arange(T)
    # noise per stream, AR(1) along ticks with unit marginal variance
    e = rng.normal(0, 1, (T, S))
    if rho:
        for t in range(1, T):
            e[t] = rho * e[t - 1] + np.sqrt(1 - rho * rho) * e[t]
    y = th_star[:, None] + e / np.sqrt(m0)
    M, P, err = 1e-9, 0.0, []
    for t in range(T):
        M = lam * M + S * m0; P = lam * P + m0 * y[t].sum()
        if t >= T // 4: err.append((P / M - th_star[t]) ** 2)
    out = {"mse": np.mean(err)}
    if keep_laps:
        Y = y.reshape(laps, n, S)
        a = n * S * m0
        b = Y.mean(axis=(1, 2))                                  # each lap's barycentre (charge add / mass add)
        bj = Y.reshape(laps, n, J, S // J).mean(axis=(1, 3))     # stream groups inside a lap
        aj = n * (S // J) * m0
        Hw = (aj * ((bj - b[:, None]) ** 2).sum(axis=1) / (J - 1)).mean()
        Hb = ((a / 2) * np.diff(b) ** 2).mean()
        d = np.diff(b); nv = Hw / a                                # noise variance of one lap's barycentre
        ve = (d ** 2).mean() - 2 * nv; ce = (d[1:] * d[:-1]).mean() + nv
        out.update(Hw=Hw, Hb=Hb, r=Hb / Hw - 1, r_raw=Hb - 1, kappa=ce / ve)
    return out

def law_lam(x):  # (1 - lam)^2 / lam = x  ->  u^2 + x u - x = 0, u = 1 - lam
    u = (-x + np.sqrt(x * x + 4 * x)) / 2
    return 1 - u

say = []
def p(*a):
    s = " ".join(str(v) for v in a); say.append(s); print(s, flush=True)

mbar = S * m0
for q in (1e-6, 1e-4):
    lam_star = law_lam(mbar * q)
    p(f"A  q = {q:g}: law gives memory {1/(1-lam_star):.1f} ticks")
    for f in (0.25, 0.5, 1.0, 2.0, 4.0):
        L = f / (1 - lam_star); lam = 1 - 1 / L
        p(f"     memory {L:8.1f} ticks ({f:4} x law): tracking error {run(q, lam, 400)['mse']:.3e}")
    o = run(q, lam_star, 800, keep_laps=True)
    p(f"B  q = {q:g}: within-lap heat {o['Hw']:.3f}, between {o['Hb']:.3f}, excess r = {o['r']:.4f};"
      f" 3r/n^2 = {3*o['r']/n**2:.3e} against mbar*q = {mbar*q:.3e}")

rho = 0.8; q = 1e-4
phi = (1 + rho) / (1 - rho)
o = run(q, law_lam(mbar * q), 800, rho=rho, keep_laps=True)
p(f"C  readings correlated along streams (rho {rho}, unit about {phi:.1f}): within-lap heat {o['Hw']:.2f};"
  f" corrected 3r/n^2 = {3*o['r']/n**2:.3e}, uncorrected 3(Hb - 1)/n^2 = {3*o['r_raw']/n**2:.3e}; true (mbar/unit)*q = {mbar*q/o['Hw']:.3e}")
lam_c = law_lam(3 * o['r'] / n ** 2); lam_u = law_lam(max(3 * o['r_raw'] / n ** 2, 1e-12)); lam_n = law_lam(mbar * q)
for name, lam in (("corrected", lam_c), ("uncorrected", lam_u), ("ignoring the correlation", lam_n)):
    p(f"     leak from the {name} reading: memory {1/(1-lam):8.1f} ticks, tracking error {run(q, lam, 400, rho=rho)['mse']:.3e}")
for f in (0.5, 2.0):
    lam = 1 - (1 - lam_c) / f
    p(f"     memory {f} x corrected: tracking error {run(q, lam, 400, rho=rho)['mse']:.3e}")
p(f"   successive excess moves correlate at {run(1e-4, law_lam(mbar*1e-4), 800, keep_laps=True)['kappa']:.2f} on a walk")
v = 2e-3
Lc = (1 / (4 * mbar * v * v)) ** (1 / 3)
o = run(0.0, 1 - 1 / Lc, 800, keep_laps=True, v=v)
p(f"D  trend v = {v:g} a tick: successive excess moves correlate at {o['kappa']:.2f}; cube law memory {Lc:.1f} ticks,"
  f" from the heat n/(2 r^(1/3)) = {n / (2 * o['r'] ** (1/3)):.1f}")
for f in (0.5, 1.0, 2.0):
    p(f"     memory {f} x cube law: tracking error {run(0.0, 1 - 1 / (f * Lc), 400, v=v)['mse']:.3e}")
open(__file__.replace("leak.py", "leak_output.txt"), "w").write("\n".join(say) + "\n")
