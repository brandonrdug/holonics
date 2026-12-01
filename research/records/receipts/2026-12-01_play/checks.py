#!/usr/bin/env python3
"""Synthetic checks for the record of December 1 on growth as play, the weave, the shaken balance,
calibration by her own act and the fovea. A host ruler on drawn material only: no passage of hers is read.

A  keep against play where only an acting part is answered (and where every part is answered)
B  a law that lives on one pair: each part's own tension read against the joint read of a balanced play
C  Kapitza: a pendulum held upside down by a shaken pivot
D  getting a grip: two receivers of unequal gain, calibrated by the world's sources or by her own act
E  the fovea: far places read by class with octave falloff, or a lag located by coincidence and read whole

Run: python3 checks.py > checks.out  (numpy; a few minutes on one core)
"""
import math
import sys
import time

import numpy as np


def part_a(seeds=100, K=12, T=20000, keep=1.0 - 1.0 / 500.0, answered="act"):
    """Twelve parts, one acts each tick. A part's answer is its mean plus a loud noise (sd 1).
    Both rules hold the same leaky store per part (count M, sum S, square Q with keep `keep`);
    they differ only in which part acts.
      keeper: the morning law read on acts: a part whose estimate falls under the body's mean estimate
              is released to dormancy, and the kept part of best estimate acts; a dormant part is
              re-expressed when its estimate rises over the price, which it can only do where it is read.
      player: every part keeps its form; each draws a state from its own spread, and the best draw acts.
    answered="act": only the acting part is answered (play). answered="all": every part is read each tick.
    All seeds run at once (one row a seed)."""
    rng = np.random.default_rng(0)
    m1 = rng.uniform(0.0, 0.4, (seeds, K))
    m1[:, 0] = 0.6
    m2 = m1.copy()
    m2[:, 0] = 0.3
    m2[:, 9] = 0.8
    rows = np.arange(seeds)
    out = {}
    for rule in ("keeper", "player"):
        nz = np.random.default_rng(1)          # the same world noise for both rules
        r2 = np.random.default_rng(2)
        M = np.ones((seeds, K))
        S = np.zeros((seeds, K))
        Q = np.ones((seeds, K))
        kept = np.ones((seeds, K), dtype=bool)
        total = np.zeros(seeds)
        held = np.zeros(seeds)
        for t in range(T):
            m = m1 if t < T // 2 else m2
            noise = nz.standard_normal((seeds, K))
            if t < 2 * K:
                act = np.full(seeds, t % K)
            else:
                mu = S / M
                if rule == "keeper":
                    cnt = kept.sum(1, keepdims=True)
                    price = np.where(cnt > 0, (mu * kept).sum(1, keepdims=True) / np.maximum(cnt, 1),
                                     mu.mean(1, keepdims=True))
                    kept = mu >= price
                    act = np.argmax(np.where(kept, mu, -np.inf), axis=1)
                else:
                    var = np.maximum(Q / M - mu * mu, 1e-6)
                    draw = mu + np.sqrt(var / M) * r2.standard_normal((seeds, K))
                    act = np.argmax(draw, axis=1)
            ans = m + noise
            total += m.max(1) - m[rows, act]
            if t >= T - 2000:
                held += (act == 9)
            M *= keep
            S *= keep
            Q *= keep
            if answered == "all":
                M += 1.0
                S += ans
                Q += ans * ans
            else:
                M[rows, act] += 1.0
                S[rows, act] += ans[rows, act]
                Q[rows, act] += ans[rows, act] ** 2
        share = held / 2000.0
        out[rule] = (int((share >= 0.8).sum()), float(total.mean()), float(np.median(share)),
                     int((share >= 0.5).sum()), int((share == 0.0).sum()))
    return out


def part_b(seeds=100, K=16, n=2000, B=0.5):
    """y = B u_i u_j + noise at the operating point u = 0, where no part has a slope of its own.
    Play: every part acts a balanced +-1 each tick, independently. Each part's own tension read is
    sum(y a_k)/n (standard error 1/sqrt(n) per unit noise); the joint read of a pair is sum(y a_k a_l)/n."""
    all_under = 0
    pair_top = 0
    for seed in range(seeds):
        rng = np.random.default_rng(seed)
        i, j = rng.choice(K, 2, replace=False)
        a = rng.choice([-1.0, 1.0], (n, K))
        y = B * a[:, i] * a[:, j] + rng.normal(0.0, 1.0, n)
        g = a.T @ y / n
        se = y.std() / math.sqrt(n)
        if np.all(np.abs(g) < 3.0 * se):
            all_under += 1
        H = (a * y[:, None]).T @ a / n
        np.fill_diagonal(H, 0.0)
        k, l = np.unravel_index(np.argmax(np.abs(H)), H.shape)
        if {int(k), int(l)} == {int(i), int(j)}:
            pair_top += 1
    return all_under, pair_top


def part_c(omega=200.0, length=0.2, g=9.81, secs=3.0):
    """theta measured from the hanging position; the pivot moves as a cos(omega t), so the pendulum
    feels gravity g - a omega^2 cos(omega t). Starting 0.05 rad from upside down at rest, it holds
    when it stays within 0.5 rad of upside down for the whole run. All pivot speeds a*omega run at once."""
    v = np.round(np.arange(1.50, 2.6001, 0.01), 2)
    a = v / omega
    dt = (2.0 * math.pi / omega) / 200.0
    steps = int(secs / dt)
    th = np.full(v.shape, math.pi - 0.05)
    w = np.zeros(v.shape)
    held = np.ones(v.shape, dtype=bool)

    def acc(t, th_):
        return -((g - a * omega * omega * math.cos(omega * t)) / length) * np.sin(th_)

    t = 0.0
    for _ in range(steps):
        k1t, k1w = w, acc(t, th)
        k2t, k2w = w + 0.5 * dt * k1w, acc(t + 0.5 * dt, th + 0.5 * dt * k1t)
        k3t, k3w = w + 0.5 * dt * k2w, acc(t + 0.5 * dt, th + 0.5 * dt * k2t)
        k4t, k4w = w + dt * k3w, acc(t + dt, th + dt * k3t)
        th = th + dt / 6.0 * (k1t + 2 * k2t + 2 * k3t + k4t)
        w = w + dt / 6.0 * (k1w + 2 * k2w + 2 * k3w + k4w)
        t += dt
        held &= np.abs(th - math.pi) < 0.5
    # the threshold: the least speed from which every faster speed holds
    thr = None
    for idx in range(len(v)):
        if held[idx:].all():
            thr = float(v[idx])
            break
    return thr, math.sqrt(2.0 * g * length), v, held


def part_d(seeds=40, T=400_000, ratio=1.3, d=0.5, width=1.0, act=1.0 / 8.0, layout=0.0, target=0.02):
    """Two receivers at +-d read a source at direction x through h(x) = exp(-x^2 / 2 width^2), with
    gains G_L = ratio * G_R. Her heading is the null of G_L^-1-corrected L against R; a gain error e in
    the log ratio moves that null by width^2 e / (2 d). Each tick a world source arrives from a direction
    drawn about `layout` (spread 1) with a lognormal loudness, and each reading carries noise.
      world:   the log ratio of the two readings averaged over ticks (it reads her gain mismatch only if
               the world is laid out evenly about her heading).
      own act: she also emits a balanced act of size `act` (in units of the world's spread) from her own
               midline, and each receiver's reading is demodulated against it.
    Returns the median tick count after which the heading error stays under `target` widths."""
    def settle(err):
        bad = np.where(np.abs(err) >= target)[0]
        return 0 if len(bad) == 0 else int(bad[-1] + 1)

    res = {"world": [], "own": []}
    for seed in range(seeds):
        rng = np.random.default_rng(seed)
        GR = 1.0
        GL = ratio
        x = rng.normal(layout, 1.0, T)
        s = np.exp(rng.normal(0.0, 0.5, T))
        hL = np.exp(-((x + d) ** 2) / (2 * width ** 2))
        hR = np.exp(-((x - d) ** 2) / (2 * width ** 2))
        world_L = GL * hL * s
        world_R = GR * hR * s
        spread = world_L.std()
        a = act * spread * rng.choice([-1.0, 1.0], T)
        h0 = math.exp(-(d ** 2) / (2 * width ** 2))
        nL = rng.normal(0.0, 0.01, T)
        nR = rng.normal(0.0, 0.01, T)
        rL_world = world_L + nL
        rR_world = world_R + nR
        # world: running mean of the log ratio of the readings
        lr = np.log(np.maximum(rL_world, 1e-9)) - np.log(np.maximum(rR_world, 1e-9))
        est = np.cumsum(lr) / np.arange(1, T + 1)
        err_w = width ** 2 * (math.log(ratio) - est) / (2 * d)
        # own act: demodulate each receiver against her act
        rL = rL_world + GL * h0 * a
        rR = rR_world + GR * h0 * a
        cL = np.cumsum(rL * a)
        cR = np.cumsum(rR * a)
        with np.errstate(divide="ignore", invalid="ignore"):
            est_o = np.log(np.abs(cL)) - np.log(np.abs(cR))
        err_o = width ** 2 * (math.log(ratio) - est_o) / (2 * d)
        err_o[~np.isfinite(err_o)] = 1.0
        res["world"].append(settle(err_w))
        res["own"].append(settle(err_o))
    return {k: (int(np.median(v)), int(np.max(v))) for k, v in res.items()}, T


def make_stream(T, rng, alpha=16, lo=200, hi=2000, Lmin=20, Lmax=60, start_rate=1.0 / 80.0):
    x = rng.integers(0, alpha, T)
    pos = np.full(T, -1)       # place within a copy (0-based), -1 outside
    after = np.full(T, -1)     # places since a copy ended (0 = first place after), -1 otherwise
    t = hi + 10
    while t < T:
        if rng.random() < start_rate:
            L = int(rng.integers(Lmin, Lmax + 1))
            d = int(rng.integers(lo, hi + 1))
            for k in range(L):
                if t + k >= T:
                    break
                x[t + k] = x[t + k - d]
                pos[t + k] = k
            t += L
            for k in range(3):
                if t + k < T:
                    after[t + k] = k
            t += 3
        else:
            t += 1
    return x, pos, after


def part_e(T=30_000, seeds=3, alpha=16, classes=4, lo=6, hi=2000):
    """Periphery: the far contact meets every source j (6 <= t - j <= 2000) whose class context (the classes of
    the three symbols before j) equals the present's, and reads its symbol x[j] whole with weight
    2^-floor(log2(t - j)); the mix with a uniform floor is the best of nine (the ruler gives it its best).
    Fovea: each lag holds a store of class evidence, log 4 for each place its class has agreed since it last
    disagreed (a source copies cleanly, so one disagreement says it is not the source now). The fovea sits at
    the lag of most evidence, reads the symbol there whole (log 16 of evidence a place it agrees), and claims a
    share c(1 - h) of the prediction: c its Boltzmann weight against every lag's evidence and the hypothesis of
    no source (the partition over lags, with each lag's prior the world's share of copied places over the lags),
    h the hazard of a copy's end a place (the world's, 1/40). The periphery fills the rest.
      released: a disagreement at the fovea (its own news) clears its evidence and its lag's store.
      not drained: the fovea's evidence and its lag's store never hear the fovea's disagreement."""
    hazard = 1.0 / 40.0
    l_class = math.log(classes)
    l_full = math.log(alpha)
    lags = np.arange(lo, hi + 1)
    mixes = np.linspace(0.1, 0.9, 9)
    out = {}
    for seed in range(seeds):
        rng = np.random.default_rng(seed)
        x, pos, after = make_stream(T, rng)
        cls = x % classes
        frac = float((pos >= 0).mean())
        prior = math.log(frac / len(lags))
        log_none = math.log(1.0 - frac)
        code_per = {m: [] for m in mixes}
        codes = {"rel": [], "nod": []}
        ev = {"rel": np.zeros(len(lags)), "nod": np.zeros(len(lags))}
        fov = {"rel": None, "nod": None}
        e = {"rel": 0.0, "nod": 0.0}
        for t in range(hi + 4, T):
            j = t - lags
            ctx = (cls[j - 1] == cls[t - 1]) & (cls[j - 2] == cls[t - 2]) & (cls[j - 3] == cls[t - 3])
            wts = np.where(ctx, 2.0 ** (-np.floor(np.log2(lags))), 0.0)
            q = np.bincount(x[j], weights=wts, minlength=alpha)
            qs = q.sum()
            q = q / qs if qs > 0 else np.full(alpha, 1.0 / alpha)
            for m in mixes:
                code_per[m].append((t, -math.log((1 - m) / alpha + m * q[x[t]])))
            p_per = 0.5 / alpha + 0.5 * q
            for kind in ("rel", "nod"):
                f = fov[kind]
                if f is None:
                    codes[kind].append((t, -math.log(p_per[x[t]])))
                    continue
                k = f - lo
                tmp = ev[kind].copy()
                tmp[k] = -np.inf
                mx = tmp.max()
                log_rest = prior + mx + math.log(np.exp(tmp - mx).sum())
                log_num = prior + e[kind]
                log_z = np.logaddexp(np.logaddexp(log_none, log_rest), log_num)
                c = math.exp(log_num - log_z) * (1.0 - hazard)
                src_sym = x[t - f]
                p = (1.0 - c) * p_per
                p[src_sym] += c
                codes[kind].append((t, -math.log(p[x[t]])))
                if x[t] == src_sym:
                    e[kind] += l_full
                elif kind == "rel":
                    e[kind] = 0.0
                    ev[kind][k] = 0.0
            agree = cls[t - lags] == cls[t]
            for kind in ("rel", "nod"):
                store = ev[kind]
                f = fov[kind]
                keep_k = None
                if kind == "nod" and f is not None:
                    keep_k = store[f - lo]
                store[:] = np.where(agree, store + l_class, 0.0)
                if kind == "rel" and f is not None and x[t] != x[t - f]:
                    store[f - lo] = 0.0
                if kind == "nod" and f is not None:
                    store[f - lo] = keep_k + (l_class if agree[f - lo] else 0.0)
                best = int(np.argmax(store))
                if f is None or store[best] > e[kind]:
                    if f is None or int(lags[best]) != f:
                        fov[kind] = int(lags[best])
                        e[kind] = float(store[best])
        out[seed] = (pos, after, code_per, codes["rel"], codes["nod"])
    totals = {m: sum(sum(c for _, c in out[s][2][m]) for s in out) for m in mixes}
    best_mix = min(totals, key=totals.get)
    rows = {name: {"copy9+": [], "after0": [], "after1-2": [], "fresh": []} for name in ("per", "rel", "nod")}
    for s, (pos, after, code_per, code_rel, code_nod) in out.items():
        for name, seq in (("per", code_per[best_mix]), ("rel", code_rel), ("nod", code_nod)):
            for t, c in seq:
                if pos[t] >= 8:
                    rows[name]["copy9+"].append(c)
                elif after[t] == 0:
                    rows[name]["after0"].append(c)
                elif after[t] in (1, 2):
                    rows[name]["after1-2"].append(c)
                elif pos[t] < 0 and after[t] < 0:
                    rows[name]["fresh"].append(c)
    summary = {name: {k: (float(np.mean(v)), len(v)) for k, v in d.items()} for name, d in rows.items()}
    return summary, float(best_mix)


def main():
    t0 = time.time()
    print("A. keep against play: seeds holding the new best part >= 80% of the last 2,000 ticks (of 100),")
    print("   mean loss over 20,000 ticks (nats), median share held")
    for answered in ("act", "all"):
        r = part_a(answered=answered)
        for rule in ("keeper", "player"):
            print(f"   answered={answered:3s} {rule:6s}: held {r[rule][0]:3d}/100  loss {r[rule][1]:8.1f}  median share {r[rule][2]:.3f}"
                  f"  share >= 0.5 in {r[rule][3]:3d}  never acts it in {r[rule][4]:3d}")
    print(f"   ({time.time() - t0:.0f} s)")
    sys.stdout.flush()

    t1 = time.time()
    under, top = part_b()
    print(f"B. the weave: every own read under 3 se in {under}/100 seeds; the joint read names the pair in {top}/100 ({time.time() - t1:.0f} s)")
    sys.stdout.flush()

    t2 = time.time()
    thr, ref, v, held = part_c()
    print(f"C. Kapitza: least pivot speed from which it holds {thr} m/s against sqrt(2 g l) = {ref:.3f} m/s "
          f"({(thr / ref - 1) * 100:+.1f}%) ({time.time() - t2:.0f} s)")
    print("   held by speed: " + " ".join(f"{vv:.2f}:{int(h)}" for vv, h in zip(v[::5], held[::5])))
    sys.stdout.flush()

    t3 = time.time()
    for act, layout in ((1.0 / 8.0, 0.0), (1.0 / 8.0, 0.15), (1.0, 0.0), (1.0, 0.15)):
        r, T = part_d(act=act, layout=layout)
        print(f"D. grip: act {act:.3f} of the world's spread, layout {layout:+.2f}: ticks until the heading stays under 0.02 widths "
              f"(median, worst of 40; {T} = never inside the run): world {r['world'][0]} ({r['world'][1]}), own act {r['own'][0]} ({r['own'][1]})")
        sys.stdout.flush()
    print(f"   ({time.time() - t3:.0f} s)")

    t4 = time.time()
    summ, mix = part_e()
    print(f"E. fovea (3 streams of 30,000; periphery's best mix {mix:.1f}): nats a place, (count)")
    for name, label in (("per", "periphery"), ("rel", "fovea released by its news"), ("nod", "fovea its news does not drain")):
        s = summ[name]
        print(f"   {label:30s} copy past 8th {s['copy9+'][0]:.3f} ({s['copy9+'][1]})  first after end {s['after0'][0]:.3f} ({s['after0'][1]})"
              f"  2nd-3rd after {s['after1-2'][0]:.3f} ({s['after1-2'][1]})  fresh {s['fresh'][0]:.3f} ({s['fresh'][1]})")
    print(f"   ({time.time() - t4:.0f} s); total {time.time() - t0:.0f} s")


if __name__ == "__main__":
    main()
