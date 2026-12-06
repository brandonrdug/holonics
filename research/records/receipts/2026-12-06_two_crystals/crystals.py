#!/usr/bin/env python3
"""Two crystals for an exponent's store (record of December 6, section 3c). No inputs; seconds.

B blocks read S streams a tick, n ticks a section. Each reading is the collision step's pseudo-observation of the block's
exponent (mass m0, y = theta_b + noise). The block's law is the shared law plus the block's own part: theta_b = theta_S + delta_b,
delta_b drawn afresh each section with spread sigma (the passages a block reads), theta_S walking slowly (q a tick) and, in one
case, jumping once. The score is the face's excess code, read as the mean of (estimate - theta_b)^2 over blocks and ticks.

  leak 2^-12, leak 2^-6   one store, built as on the card: each block starts the section from the shared mass and charge, adds
                          its own readings, all leaked a tick; the host fuses G = sum_b G_b - (B - 1) G0 (charges likewise);
  two crystals            the face reads the barycentre of the slow crystal, entered at the mass AM_S/(A + M_S) (the block's
                          spread and the slow law's own uncertainty), and the block's fast crystal (its own readings this
                          section); at the section's end the spread 1/A is read from the blocks' heat against each other
                          in the section (siblings at one time, so the shared law's drift does not enter) and named only where
                          its gain passes its naming cost (half a log of the degrees counted); one block names no spread; the slow absorbs each fast crystal with the reduced mass
                          A M_b/(A + M_b), and it melts when a fresh crystal's two-part code plus j bits beats staying.
                          No leak picked: where the shared law also drifts, section 3b's law read at the
                          section's grain from the heat between consecutive absorbed barycentres sets the slow crystal's.
Floats are the ruler's."""
import numpy as np

S, n, m0 = 24, 512, 1.0

def world(rng, B, sections, sigma, q, jump=0.0):
    T = n * sections
    thS = np.cumsum(rng.normal(0, np.sqrt(q), T))
    if jump: thS[T // 2:] += jump
    delta = np.repeat(rng.normal(0, sigma, (sections, B)), n, axis=0) if sigma else np.zeros((T, B))
    th = thS[:, None] + delta
    ybar = th + rng.normal(0, 1, (T, B)) / np.sqrt(S * m0)        # a block's S readings a tick, pooled
    return th, ybar

def leaky(th, ybar, lam, G=1.0):
    T, B = th.shape; a = S * m0
    M0, P0, err = G, 0.0, 0.0
    for s0 in range(0, T, n):
        Mb = np.full(B, M0); Pb = np.full(B, P0)
        for t in range(s0, s0 + n):
            est = Pb / Mb; err += ((est - th[t]) ** 2).sum()
            Mb = lam * Mb + a; Pb = lam * Pb + a * ybar[t]
        M0, P0 = Mb.sum() - (B - 1) * lam ** n * M0, Pb.sum() - (B - 1) * lam ** n * P0
    return err / th.size

def crystals(th, ybar, G=1.0, drift=False):
    T, B = th.shape; a = S * m0
    MS, PS, err, num, den, k, melts = G, 0.0, 0.0, 0.0, 0.0, 0, 0
    A = 1e12; hsum = hcnt = 0.0; prev = None; hs, ms = [], []
    for s0 in range(0, T, n):
        k += 1; thS = PS / MS
        Ae = A * MS / (A + MS)                                         # the block's opening mass: the spread and the slow law's own
        Mb = np.zeros(B); Cb = np.zeros(B)
        for t in range(s0, s0 + n):
            est = (Ae * thS + Cb) / (Ae + Mb); err += ((est - th[t]) ** 2).sum()
            Mb += a; Cb += a * ybar[t]
        f = Cb / Mb
        if B > 1:                                                      # spread: the blocks against each other in this section
            W = Mb.sum(); fw = (Mb * f).sum() / W
            hs.append((Mb * (f - fw) ** 2).sum()); ms.append(W - (Mb ** 2).sum() / W)
        A = 1e12
        if hs:
            H_, M_ = np.array(hs), np.array(ms); dof = B - 1
            var = (H_ - dof).sum() / M_.sum()
            if var > 0:                                                # a spread is named only where it pays its naming
                x = M_ / dof * var
                gain = (H_ / 2 * x / (1 + x) - dof * np.log1p(x) / 2).sum()
                if gain > 0.5 * np.log(dof * len(H_)): A = 1 / var
        nu = A * Mb / (A + Mb); nub = nu.sum(); fb = (nu * f).sum() / nub
        kap = nub * MS / (nub + MS)
        stay = kap * (fb - thS) ** 2 / 2
        replace = 0.5 * np.log(1 + nub / G) + np.log2(k) * np.log(2)
        lamS = 1.0
        if drift and prev is not None:                               # section 3b's law at the section's grain
            hsum += (nub * prev[1] / (nub + prev[1])) * (fb - prev[0]) ** 2; hcnt += 1
            x = max(3 * (hsum / hcnt - 1), 0.0)                       # nub * q_section = 3r
            lamS = 1 - (-x + np.sqrt(x * x + 4 * x)) / 2
        prev = (fb, nub)
        if stay > replace:
            MS, PS = G + nub, G * thS + nub * fb; hs, ms = [], []; melts += 1
        else:
            MS, PS = lamS * MS + nub, lamS * PS + nub * fb
    return err / th.size, melts

out = []
def p(*x):
    s = " ".join(str(v) for v in x); out.append(s); print(s, flush=True)

cases = [("shared law (sigma 0), 16 blocks", 16, 0.0, 1e-8, 0.0),
         ("blocks spread (sigma 0.3), 16 blocks", 16, 0.3, 1e-8, 0.0),
         ("blocks spread near the noise (sigma 0.01), 16 blocks", 16, 0.01, 1e-8, 0.0),
         ("one block (one stream's case), sigma 0", 1, 0.0, 1e-8, 0.0),
         ("one block, its law moving between sections (sigma 0.02)", 1, 0.02, 1e-8, 0.0),
         ("blocks spread (sigma 0.1), shared law jumps by 1 halfway", 16, 0.1, 1e-8, 1.0)]
for name, B, sigma, q, jump in cases:
    rng = np.random.default_rng(12)
    th, ybar = world(rng, B, 60, sigma, q, jump)
    e12 = leaky(th, ybar, 1 - 2 ** -12); e6 = leaky(th, ybar, 1 - 2 ** -6)
    ec, melts = crystals(th, ybar); ed, meltd = crystals(th, ybar, drift=True)
    p(f"{name}:\n   excess code x 1e-4: leak 2^-12 {e12*1e4:9.3f}   leak 2^-6 {e6*1e4:9.3f}   two crystals {ec*1e4:9.3f} (melts {melts})"
      f"   with the slow crystal's drift read {ed*1e4:9.3f} (melts {meltd})")

# the opening mass: a family of exponents spread by sigma_f around their barycentre; a fresh member opened at mass G
p("opening a fresh exponent (excess code over its first 64 readings x 1e-4), family spread sigma_f:")
for sf in (0.1, 0.5, 1.0):
    rng = np.random.default_rng(3)
    row = []
    for G in (1.0, 4.0, 64.0, 1 / sf ** 2):
        e = 0.0
        for trial in range(400):
            th0 = rng.normal(0, sf); a = m0               # one reading a tick on a fresh member, opened at the family barycentre 0
            M, P = G, 0.0
            for t in range(64):
                e += (P / M - th0) ** 2; y = th0 + rng.normal(0, 1) / np.sqrt(a); M += a; P += a * y
        row.append(e / (400 * 64))
    p(f"   sigma_f {sf}: G 1 {row[0]*1e4:8.1f}   G 4 {row[1]*1e4:8.1f}   G 64 {row[2]*1e4:8.1f}   G = 1/sigma_f^2 = {1/sf**2:g}: {row[3]*1e4:8.1f}")
open(__file__.replace("crystals.py", "crystals_output.txt"), "w").write("\n".join(out) + "\n")
