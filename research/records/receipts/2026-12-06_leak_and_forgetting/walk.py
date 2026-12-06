#!/usr/bin/env python3
"""The walk's value with forgetting (record of December 6, the lead's two misses, part 2). No inputs.

K slices; slice s holds a retained mass Ntil_s that leaks by lam_s a tick (leak and halving together, lifetime tau_s) and gains one
per place read; her news on its places is T_s = B_s + d_s/(2 Ntil_s) (alpha = 1, the record's d/(2N)); the admitted future weighs slice s by q_s. One place is
read a tick. The score is the admitted-future code sum_s q_s T_s (bits a place), averaged after the opening, with the largest
gap any slice sat unread and the code's swing.

  old     read argmax q_s e_s / N_s, N_s = reads ever, e_s = the drop of her news between the last two octaves of the slice's
          reads, renewed at each doubling (the law of section 1 as built);
  old+    the same with a drop that came out negative (forgetting outran the reads) held at a hair above zero;
  new     read argmax q_s tau_s (T_s - B_s) / Ntil_s, T_s carried while unread (the value of a read: its saving integrated over
          the deposit's lifetime, q_s tau_s (-dT_s/dNtil));
  new-read the same with the slice's free directions d_s read every lap: her news at each read against 1/(2 Ntil_s), a least-
          squares line (the excess is d_s/(2 Ntil_s)), with a scatter of one bit on every place's news;
  steady  the allocation that equalizes q_s tau_s (-dT_s/dNtil) at Ntil_s = pi_s tau_s, read by stride (the bound the new law
          reaches);
  share   read in proportion to q_s.
Floats are the ruler's."""
import numpy as np

rng = np.random.default_rng(6)
K, alpha, TICKS, OPEN, NOISE = 12, 1.0, 300_000, 50_000, 1.0
d = rng.uniform(4, 12, K); A = d / 2; B = rng.uniform(0.5, 2, K)   # excess d/(2N): the record's law (alpha 1)
q = 1 / np.arange(1, K + 1); q /= q.sum()
tau = np.exp(rng.uniform(np.log(300), np.log(6000), K)); lam = 1 - 1 / tau

def code(Nt): return B + A * Nt ** (-alpha)          # Nt = 1 (the opening mass) + what is retained

def simulate(choose):
    Nt = np.ones(K); N = np.ones(K); last = np.zeros(K); gap = np.zeros(K)
    st = {"e": A * (2 ** alpha - 1) * 1.0, "hist": [dict() for _ in range(K)], "credit": np.zeros(K),
          "S": np.zeros((K, 5)), "Nt": Nt}
    total = []
    for t in range(TICKS):
        s = choose(Nt, N, st)
        T_read = code(Nt)[s] + NOISE * rng.normal()      # her news on the place read, with the place's own scatter
        x = 1 / (2 * Nt[s]); st["S"][s] += (1, x, T_read, x * x, x * T_read)
        Nt = 1 + (Nt - 1) * lam; Nt[s] += 1; N[s] += 1
        if t >= OPEN: gap = np.maximum(gap, t - last)
        last[s] = t
        n = int(N[s])
        if n & (n - 1) == 0:                       # a doubling of the slice's reads: renew its octave drop
            h = st["hist"][s]; h[n] = T_read
            if n // 2 in h: st["e"][s] = h[n // 2] - T_read
        if t >= OPEN: total.append(float(q @ code(Nt)))
    total = np.array(total)
    return total.mean(), total.std(), gap.max()

def old(Nt, N, st): return int(np.argmax(q * st["e"] / N))
def old_pos(Nt, N, st): return int(np.argmax(q * np.maximum(st["e"], 1e-9) / N))
def new(Nt, N, st): return int(np.argmax(q * tau * (code(Nt) - B) / Nt))
def new_est(Nt, N, st):
    # d_s and the floor read every lap by least squares of her news on 1/(2 Ntil) at each read (forgetting moves Ntil both ways)
    n_, sx, sy, sxx, sxy = st["S"].T
    var = n_ * sxx - sx * sx
    dhat = np.where((n_ >= 3) & (var > 0), (n_ * sxy - sx * sy) / np.where(var > 0, var, 1), 8.0)
    return int(np.argmax(q * tau * np.maximum(dhat, 1e-3) / (2 * Nt * Nt)))
def share(Nt, N, st):
    st["credit"] += q; s = int(np.argmax(st["credit"])); st["credit"][s] -= 1; return s

# the steady allocation: q tau alpha A (pi tau)^(-alpha-1) = mu, sum pi = 1
def pi_of(mu): return (q * tau * alpha * A / mu) ** (1 / (alpha + 1)) / tau
lo, hi = 1e-12, 1e3
for _ in range(200):
    mid = np.sqrt(lo * hi)
    lo, hi = (mid, hi) if pi_of(mid).sum() > 1 else (lo, mid)
PI = pi_of(np.sqrt(lo * hi)); PI /= PI.sum()
def steady(Nt, N, st):
    st["credit"] += PI; s = int(np.argmax(st["credit"])); st["credit"][s] -= 1; return s

out = []
def p(*a):
    s = " ".join(str(v) for v in a); out.append(s); print(s, flush=True)
p(f"{K} slices, alpha {alpha}, lifetimes {tau.min():.0f} to {tau.max():.0f} ticks; steady-state bound {float(q @ code(PI * tau)):.4f} bits a place")
for name, f in (("old", old), ("old+", old_pos), ("new", new), ("new-read", new_est), ("steady", steady), ("share", share)):
    m, sd, g = simulate(f)
    p(f"  {name:6s}: admitted-future code {m:.4f} bits a place, swing {sd:.4f}, longest unread gap {g:.0f} ticks")
open(__file__.replace("walk.py", "walk_output.txt"), "w").write("\n".join(out) + "\n")
