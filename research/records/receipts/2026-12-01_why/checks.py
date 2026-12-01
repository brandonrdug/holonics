"""Synthetic checks for the record of 2026-12-01 on the recursive why, sufficiency, needless terms and moves as
place operators. The guesses are fixed in GUESSES.md.

  E  a needless term kept in a loop near closure: its standing spread, and where the place's own halt fires;
  F  a reversal read by a fovea placed by coincidence over lags only, against one placed over lags and a rate.

Everything is synthetic; no state of the machine is read.
"""

import math

import numpy as np

S = 8
SPREAD = 0.01
SIGMA = 0.01


def centred(z):
    return z - z.mean(axis=-1, keepdims=True)


def draw_place(rng):
    """Habit and evidence faces over S symbols with a disagreement of 1 to 4 bits on symbol 0 (as the closure receipt)."""
    zf = rng.normal(0.0, 1.5, S)
    zv = zf + rng.normal(0.0, 0.5, S)
    d_bits = rng.uniform(1.0, 4.0)

    def gap(delta):
        z = zv.copy()
        z[0] += delta
        lv = z - np.log(np.exp(z).sum())
        lf = zf - np.log(np.exp(zf).sum())
        return (lv[0] - lf[0]) / np.log(2.0) - d_bits

    lo, hi = -40.0, 40.0
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if gap(mid) > 0:
            hi = mid
        else:
            lo = mid
    zv[0] += 0.5 * (lo + hi)
    sf, sv = rng.uniform(0.2, 1.0, 2)
    return centred(zf), centred(zv), 1.0 / sf, 1.0 / sv


def dwell(rng, lf, lv, wf, wv, sigma, rounds=10_000):
    """The closure receipt's B′ dwell with a needless fluctuation of `sigma` a symbol entering each round."""
    meet = (wf * lf + wv * lv) / (wf + wv)
    eta = 1.0 / 20.0
    x = centred(rng.normal(0.0, 1.0, S))
    last = None
    for t in range(rounds):
        nx = x + eta * (wf * (lf - x) + wv * (lv - x)) + sigma * rng.normal(0.0, 1.0, S)
        change = np.abs(nx - x).max()
        x = nx
        if last is not None and last > 0:
            rho = min(change / last, 0.999)
            if change * rho / (1.0 - rho) < SPREAD:
                return t + 1, float(np.abs(x - meet).max())
        last = change
    return None, float(np.abs(x - meet).max())


def part_e(seed=20261203, places=200):
    rng = np.random.default_rng(seed)
    ratio = []
    kept_out, cut_out = 0, 0
    kept_rounds, cut_rounds = [], []
    kept_never = 0
    for _ in range(places):
        lf, lv, wf, wv = draw_place(rng)
        meet = (wf * lf + wv * lv) / (wf + wv)
        eta = 1.0 / 20.0
        rho = 1.0 - eta * (wf + wv)
        # (a) standing deviation with the term kept, no halt
        x = meet.copy()
        dev = []
        for t in range(10_000):
            x = x + eta * (wf * (lf - x) + wv * (lv - x)) + SIGMA * rng.normal(0.0, 1.0, S)
            if t >= 1_000:
                dev.append(x - meet)
        dev = np.array(dev)
        ratio.append(float(dev.std()) / (SIGMA / math.sqrt(1.0 - rho ** 2)))
        # (b), (c) the halt with the term kept and cut
        r_k, d_k = dwell(rng, lf, lv, wf, wv, SIGMA)
        r_c, d_c = dwell(rng, lf, lv, wf, wv, 0.0)
        if r_k is None:
            kept_never += 1
        else:
            kept_rounds.append(r_k)
            kept_out += d_k > SPREAD
        cut_rounds.append(r_c)
        cut_out += d_c > SPREAD
    return {
        "spread_ratio_median": float(np.median(ratio)),
        "spread_ratio_range": (float(np.min(ratio)), float(np.max(ratio))),
        "kept_halted": places - kept_never,
        "kept_halted_outside_spread": kept_out,
        "kept_share_outside_of_halted": kept_out / max(1, places - kept_never),
        "cut_halted_outside_spread": cut_out,
        "kept_rounds_median": float(np.median(kept_rounds)) if kept_rounds else None,
        "cut_rounds_median": float(np.median(cut_rounds)),
    }


def make_stream(T, rng, alpha=16, lo=200, hi=2000, Lmin=20, Lmax=60, start_rate=1.0 / 80.0):
    x = rng.integers(0, alpha, T)
    pos = np.full(T, -1)
    kind = np.full(T, -1)  # 0 copy, 1 reversal
    after = np.full(T, -1)
    t = hi + 100
    while t < T:
        if rng.random() < start_rate:
            L = int(rng.integers(Lmin, Lmax + 1))
            d = int(rng.integers(lo, hi + 1))
            rev = int(rng.random() < 0.5)
            j0 = t - d
            for k in range(L):
                if t + k >= T:
                    break
                x[t + k] = x[j0 + L - 1 - k] if rev else x[j0 + k]
                pos[t + k] = k
                kind[t + k] = rev
            t += L
            for k in range(3):
                if t + k < T:
                    after[t + k] = k
            t += 3
        else:
            t += 1
    return x, pos, kind, after


def part_f(T=30_000, seeds=3, alpha=16, lo=6, hi=2060):
    hazard = 1.0 / 40.0
    l_full = math.log(alpha)
    lags = np.arange(lo, hi + 1)
    rows = {f: {"copy5+": [], "rev5+": [], "fresh": []} for f in ("lag", "rate")}
    for seed in range(seeds):
        rng = np.random.default_rng(seed)
        x, pos, kind, after = make_stream(T, rng, alpha)
        frac = float((pos >= 0).mean())
        log_none = math.log(1.0 - frac)
        ev_c = np.zeros(len(lags))
        ev_r = np.zeros(2 * T + 10)
        for t in range(hi + 200, T):
            # hypotheses with the evidence held up to t - 1
            cs = np.arange(2 * t - hi, 2 * t - lo + 1)
            e_r = ev_r[cs]
            pred_c = x[t - lags]
            pred_r = x[cs - t]
            for f in ("lag", "rate"):
                if f == "lag":
                    es = ev_c
                    preds = pred_c
                else:
                    es = np.concatenate([ev_c, e_r])
                    preds = np.concatenate([pred_c, pred_r])
                prior = math.log(frac / len(es))
                b = int(np.argmax(es))
                mx = es.max()
                log_all = prior + mx + math.log(np.exp(es - mx).sum())
                log_z = np.logaddexp(log_none, log_all)
                share = math.exp(prior + es[b] - log_z) * (1.0 - hazard)
                p = (1.0 - share) / alpha + (share if preds[b] == x[t] else 0.0)
                c = -math.log(p)
                if pos[t] >= 4:
                    rows[f]["rev5+" if kind[t] == 1 else "copy5+"].append(c)
                elif pos[t] < 0 and after[t] < 0:
                    rows[f]["fresh"].append(c)
            ev_c = np.where(pred_c == x[t], ev_c + l_full, 0.0)
            ev_r[cs] = np.where(pred_r == x[t], e_r + l_full, 0.0)
    return {f: {k: (float(np.mean(v)), len(v)) for k, v in d.items()} for f, d in rows.items()}


def part_f_sources(T=30_000, seeds=3, lo=200, hi=2000, Lmin=20, Lmax=60, start_rate=1.0 / 80.0, alpha=16):
    """Read after F's lag-only clause missed: of the reversed places past their fourth, the share whose source place a
    reversal wrote. Such a place is a reversal of a reversal, a copy at a held lag (two half-turns compose to a
    translation), which a fovea over lags alone reads. The runs are redrawn from the same seeds as make_stream."""
    tot, rr = 0, 0
    for seed in range(seeds):
        rng = np.random.default_rng(seed)
        x, pos, kind, after = make_stream(T, rng, alpha)
        rng = np.random.default_rng(seed)
        rng.integers(0, alpha, T)
        t = hi + 100
        while t < T:
            if rng.random() < start_rate:
                L = int(rng.integers(Lmin, Lmax + 1))
                d = int(rng.integers(lo, hi + 1))
                rev = int(rng.random() < 0.5)
                j0 = t - d
                for k in range(L):
                    if t + k >= T:
                        break
                    if rev and k >= 4 and t + k >= 2060 + 200:
                        tot += 1
                        rr += int(kind[j0 + L - 1 - k] == 1)
                t += L + 3
            else:
                t += 1
    return {"reversed_places_past_fourth": tot, "source_written_by_a_reversal": rr, "share": rr / tot}


if __name__ == "__main__":
    print("E", part_e())
    print("F", part_f())
    print("F sources", part_f_sources())
