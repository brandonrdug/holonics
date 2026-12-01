"""Host receipts for the record of December 1 on the expression law (a part founded where its tension pays its price, retired where it
stops paying, under a budget whose price is a store) and on centers between limbs. Synthetic material only; seeded; python3 -I checks.py.

A. Two tubes share one flux I; each grows by its own flux to the power mu and decays: dD/dt = (I D/(D1 + D2))^mu - D. The split's
   perturbation grows at mu - 1: shared at mu < 1, neutral at mu = 1, taken by one tube at mu > 1.
B. The expression law on a world whose law changes. 40 candidate parts (features); the target uses parts 0-5 for 2,000 steps and parts
   3-8 after. Every grip of 200 steps the learner reads each unexpressed part's tension (the share of the residual it would remove), founds
   it where that exceeds the price plus the two-part founding cost over the grip (1/2 ln n nats a coordinate), and retires an expressed
   part whose own share has fallen under the price; the price is a store charged by the count over a budget of 8 (the law as fixed).
   Corrected after its miss: a held coordinate pays its 1/2 ln n as well, a founding pays its choice among K candidates (ln K) on top,
   and the price reads the count asked for at the price. Against: never retiring, and founding with no two-part cost. Read: the residual code (nats a step) on each half's last 1,000 steps, the parts held,
   and the foundings of parts the world never used.
C. A center between a sound limb and a text limb. Eight words; each sounds as a tone (period 8 to 30 samples, duration 30 to 90, jitter
   3%, onset after up to 40 samples of silence) and is spelled with a first letter of its own; the text arrives a lag after the tone ends.
   The sound limb is a bank of circles (primes 7 to 37 by band) driven by the samples. The center reads the bank's energies through a
   leaky store of time constant tau, at the text's arrival (the coarse clock both limbs share), and is founded by one tension read on the
   first half of 600 utterances and read on the second: the code of the first letter, bits. Against: no center (3 bits), and a center
   timed to the sound at a fixed offset from the utterance's start (a fine alignment); and the bank's energy averaged over the utterance's
   own span, which no reader is handed (the limb's resolution, the floor timing cannot pass). Swept: tau, and the lag's spread.
"""
import math

import numpy as np

rng = np.random.default_rng(20261201)


def part_a():
    print("A. two tubes sharing one flux (I = 2; start split 0.55 / 0.45)")
    for mu in (0.5, 1.0, 2.0):
        d = np.array([0.55, 0.45])
        for _ in range(4000):
            q = 2.0 * d / d.sum()
            d = d + 0.01 * (q ** mu - d)
        print(f"   mu = {mu:.1f}: rest {d[0]:.3f} / {d[1]:.3f} (share of tube one {d[0] / d.sum():.3f}); linear rate of the split mu - 1 = {mu - 1:+.1f}")
    print("   prediction: shared at 0.5, the start's split kept at 1.0, one tube at 2.0")


def part_b():
    n_parts, T, grip, budget = 40, 4000, 200, 8
    X = rng.standard_normal((T, n_parts))
    w = np.zeros((T, n_parts))
    w[:2000, 0:6] = 0.8
    w[2000:, 3:9] = 0.8
    y = (X * w).sum(1) + rng.standard_normal(T)
    used = set(range(9))

    def run(retire, two_part, corrected):
        held, price, out, chance = [], 0.0, [], 0
        coef = {}
        lam = 1e-3
        P = None
        for g0 in range(0, T, grip):
            Xg, yg = X[g0:g0 + grip], y[g0:g0 + grip]
            # deposit: least squares on the held parts over this grip (the grip's own fit)
            # the code is read prequentially: this grip under the coefficients the grip before deposited
            pred = Xg[:, list(coef)] @ np.array(list(coef.values())) if coef else np.zeros(len(yg))
            out.append((g0, float(np.mean((yg - pred) ** 2))))
            if held:
                A = Xg[:, held]
                c, *_ = np.linalg.lstsq(A, yg, rcond=None)
                r = yg - A @ c
            else:
                r = yg.copy()
            v = float(np.mean(r ** 2))
            n = len(yg)
            cost = 0.5 * math.log(n) / n if two_part else 0.0
            # retire: an expressed part whose own share of the residual it removes has fallen under the price
            if retire and held:
                keep = []
                for k, j in enumerate(held):
                    others = [h for h in held if h != j]
                    if others:
                        c2, *_ = np.linalg.lstsq(Xg[:, others], yg, rcond=None)
                        v2 = float(np.mean((yg - Xg[:, others] @ c2) ** 2))
                    else:
                        v2 = float(np.mean(yg ** 2))
                    share = 0.5 * math.log(v2 / v)
                    # as fixed: a held part pays the price alone; corrected: every held coordinate pays its two-part cost too
                    if share > price + (cost if corrected else 0.0):
                        keep.append(j)
                held = keep
            # found: tension of each unexpressed part = nats a step it would remove
            gains = []
            for j in range(n_parts):
                if j in held:
                    continue
                xj = Xg[:, j]
                b = float(r @ xj) / float(xj @ xj)
                v1 = float(np.mean((r - b * xj) ** 2))
                gains.append((0.5 * math.log(v / v1), j))
            gains.sort(reverse=True)
            # corrected: a founding also pays its choice among the candidates (ln K nats), so founding costs more than keeping
            found_cost = cost + (math.log(len(gains)) / n if (corrected and two_part) else 0.0)
            demand = len(held) + sum(1 for gval, j in gains if gval > price + found_cost)
            for gval, j in gains:
                if gval > price + found_cost and (len(held) < budget or not retire):
                    held.append(j)
                    chance += j not in used
            # the price: a store charged by the count over the budget (as fixed: the count held; corrected: the count asked for at the price)
            load = demand if corrected else len(held)
            price = max(0.0, price + 0.01 * (load - budget) / budget)
            if held:
                c, *_ = np.linalg.lstsq(Xg[:, held], yg, rcond=None)
                coef = dict(zip(held, c))
            else:
                coef = {}
        def code(lo, hi):
            vs = [v for g, v in out if lo <= g < hi]
            return 0.5 * math.log(np.mean(vs))
        return code(1000, 2000), code(3000, 4000), sorted(held), chance

    print("B. the expression law on a world whose law changes (code read on each grip under the grip before's fit, nats a step: 1/2 ln of the residual power; the noise's own 0)")
    for name, ret, tp, cor in (("the law as fixed", True, True, False), ("the law corrected", True, True, True),
                               ("never retire", False, True, True), ("no two-part cost", True, False, True)):
        c1, c2, held, chance = run(ret, tp, cor)
        print(f"   {name:18s} first half {c1:.3f}, second half {c2:.3f}; held at the end {held}; foundings of unused parts {chance}")
    print("   prediction, fixed on the law as fixed: the law ends holding parts 3-8 and codes the second half near the noise; never retiring")
    print("   keeps 0-2 and fills its budget; with no two-part cost it founds unused parts. The corrected rows were added after the miss.")


def bank_periods(lo, hi):
    def prime(n):
        return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))
    out, p = [], lo
    while p <= hi:
        while not prime(p):
            p += 1
        out.append(p)
        p = int(math.ceil(p * (1 + 1 / (2 * math.pi))))
    return np.array(out, float)


def part_c():
    words = 8
    periods = np.array([8, 10, 12.5, 15, 18, 21.5, 25.5, 30])
    P = bank_periods(7, 40)
    G = (1 - 1 / (2 * P)) * np.exp(2j * np.pi / P)

    def utterances(n, lag_spread, seed):
        r = np.random.default_rng(seed)
        sound, events = [], []
        t = 0
        for _ in range(n):
            k = int(r.integers(words))
            sil = int(r.integers(0, 41))
            dur = int(r.integers(30, 91))
            per = periods[k] * (1 + 0.03 * r.standard_normal())
            amp = r.uniform(0.6, 1.4)
            tone = amp * np.sin(2 * np.pi * np.arange(dur) / per + r.uniform(0, 2 * np.pi))
            start = t
            seg = np.concatenate([np.zeros(sil), tone])
            lag = int(r.integers(0, lag_spread + 1))
            seg = np.concatenate([seg, np.zeros(lag)])
            sound.append(seg)
            t += len(seg)
            events.append((start, t, k))  # text arrives at t (end of tone plus lag)
        s = np.concatenate(sound) + 0.3 * r.standard_normal(t)
        return s, events

    def bank_energy(s):
        Q = np.zeros(len(P), complex)
        E = np.empty((len(s), len(P)))
        for i, v in enumerate(s):
            Q = G * Q + (1 - np.abs(G)) * v
            E[i] = np.abs(Q) ** 2
        return E

    def fit_read(F, k, half):
        F = np.log(F + 1e-9)
        F = (F - F[:half].mean(0)) / (F[:half].std(0) + 1e-9)
        F = np.concatenate([F, np.ones((len(F), 1))], 1)
        Y = np.eye(words)[k]
        W = np.zeros((F.shape[1], words))

        def face(W, Fm):
            z = Fm @ W
            z -= z.max(1, keepdims=True)
            p = np.exp(z)
            return p / p.sum(1, keepdims=True)

        def code(W, lo, hi):
            p = face(W, F[lo:hi])
            return float(-np.log2(p[np.arange(hi - lo), k[lo:hi]] + 1e-12).mean())
        for _ in range(8):  # one tension read, repeated toward rest on the first half
            g = Y[:half] - face(W, F[:half])
            B, *_ = np.linalg.lstsq(F[:half], g, rcond=None)
            al = [2.0 ** e for e in range(-4, 6)]
            a = min(al, key=lambda x: code(W + x * B, 0, half))
            W = W + a * B
        return code(W, half, len(k))

    print("C. a center between a sound limb and a text limb (code of the word's first letter on the held half, bits; none: 3.000)")
    n, half = 600, 300
    for lag_spread in (100, 400):
        s, ev = utterances(n, lag_spread, 31 + lag_spread)
        E = bank_energy(s)
        k = np.array([e[2] for e in ev])
        fine = np.array([E[min(e[0] + 40, len(E) - 1)] for e in ev])
        tone = np.array([E[e[0]:e[1]].mean(0) for e in ev])
        row = [f"the utterance's own span {fit_read(tone, k, half):.3f}", f"fine (offset 40) {fit_read(fine, k, half):.3f}"]
        for tau in (5, 20, 80, 320, 1280):
            a = 1 - 1 / tau
            S = np.zeros(len(P)); store = np.empty_like(E)
            for i in range(len(E)):
                S = a * S + (1 - a) * E[i]
                store[i] = S
            F = np.array([store[e[1] - 1] for e in ev])
            row.append(f"tau {tau} {fit_read(F, k, half):.3f}")
        mean_gap = np.mean([e[1] - e[0] for e in ev])
        print(f"   lag spread {lag_spread:3d} (mean utterance {mean_gap:.0f} samples): " + "; ".join(row))
    print("   prediction: the fine alignment stays above 1 bit; the store at a tau that covers the lag reads under half a bit, and a tau")
    print("   long beside the utterance mixes the one before and rises again")


if __name__ == "__main__":
    part_a(); print(); part_b(); print(); part_c()
