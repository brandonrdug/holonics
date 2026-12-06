#!/usr/bin/env python3
"""When a standing part rests (record of December 6, section 4a). No inputs; seconds.

P parts over many laps. Each lap a part shows its evidence: its leave-one-out saving less upkeep while it stands, its prequential
saving as a trial while it rests (the arena steps it), both with scatter sd. Its worth mu_i(t) changes sign at random laps; in
the opening laps every part saves more (the machine is poor), a bonus E that fades over tau0 laps. Resting releases its stores, so
standing again pays the relearning cost Rre. Score: the true worth of the standing parts summed over laps, less the relearning
paid, in bits; and how often a part stands when its worth is positive.
  restarted  the balance begun afresh at founding, a part resting when its last two laps' evidence sums below zero;
  bank       everything since founding, resting when the bank is spent;
  log-odds   L <- S - u + log2((1 - a)2^L + a) - log2(a 2^L + 1 - a), stand where L > 0, with the switch price j = log2 K plus
             the relearning cost carried as hysteresis (a part crosses only past it); also without that price.
Every policy founds (or revives) a resting part when its evidence since resting passes 2 log2 K (+ Rre where stores were
released). Floats are the ruler's."""
import numpy as np

P, LAPS, K = 200, 750, 4096
sd, Rre, E, tau0, flip = 300.0, 200.0, 3000.0, 30.0, 1 / 150
j = np.log2(K); a = 2.0 ** -j

def worlds(seed):
    rng = np.random.default_rng(seed)
    mu0 = rng.choice([500.0, 50.0, -50.0, -500.0], P)
    mu = np.empty((LAPS, P)); cur = mu0.copy()
    for t in range(LAPS):
        f = rng.random(P) < flip; cur[f] = -cur[f]
        mu[t] = cur + E * np.exp(-t / tau0)
    ev = mu + rng.normal(0, sd, (LAPS, P))
    return mu, ev

def run(mu, ev, policy):
    stand = np.zeros(P, bool); acc = np.zeros(P); last = np.zeros(P); L = np.zeros(P); released = np.zeros(P, bool)
    worth = relearn = 0.0; right = 0
    for t in range(LAPS):
        e = ev[t]
        if policy.startswith("log-odds"):
            Lp = np.log2((1 - a) * 2.0 ** np.minimum(L, 60) + a) - np.log2(a * 2.0 ** np.minimum(L, 60) + 1 - a)
            L = Lp + e
            hyst = Rre if policy == "log-odds" else 0.0      # crossing back costs the relearning: carry it as hysteresis
            new_stand = np.where(stand, L > -hyst, L > hyst + 2 * j)
        else:
            acc = acc + e
            new_stand = stand.copy()
            if policy == "restarted":
                rest = stand & (last + e < 0)
            else:
                rest = stand & (acc < 0)
            found = (~stand) & (acc > 2 * j + Rre * released)
            new_stand[rest] = False; new_stand[found] = True
            acc[rest | found] = 0.0
            last = e
        revived = new_stand & ~stand & released
        relearn += Rre * revived.sum()
        released |= stand & ~new_stand
        stand = new_stand
        worth += mu[t][stand].sum(); right += (stand == (mu[t] > 0)).sum()
    return worth - relearn, relearn, right / (LAPS * P)

out = []
def p(*x):
    s = " ".join(str(v) for v in x); out.append(s); print(s, flush=True)
p(f"{P} parts, {LAPS} laps, K {K} (j = {j:.0f} bits), lap scatter {sd} bits, relearning {Rre} bits, opening bonus {E} fading over {tau0} laps")
for name in ("restarted", "bank", "log-odds, no relearning price", "log-odds"):
    r = np.array([run(*worlds(s), name) for s in (1, 2, 3)])
    p(f"  {name:30s}: net worth {r[:,0].mean()/1e6:7.3f} Mbit (seeds {', '.join(f'{v/1e6:.3f}' for v in r[:,0])}),"
      f" relearning paid {r[:,1].mean()/1e3:7.1f} kbit, standing right {r[:,2].mean():.3f}")
open(__file__.replace("rest.py", "rest_output.txt"), "w").write("\n".join(out) + "\n")
