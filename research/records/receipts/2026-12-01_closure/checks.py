"""Synthetic checks for the record of 2026-12-01 on closure, frustration and grokking.

Parts (the guesses are fixed in GUESSES.md):
  A  a place that hears itself: the undamped round is a half-turn, a heat store charged by its own change damps it;
  B  a round that does not hear itself: it halts at the precision-weighted meet, and the heat there stands;
  C  the heat closes only by a deposit that moves the stores toward the meet;
  D  grokking as squares closing: the square defect on her own outputs tracks the unshown error under friction.

Everything is synthetic; no state of the machine is read. Faces are held as centred log faces (the log face less its
mean over the symbols), in which a face's news, minus its log face, is minus the centred face itself.
"""

import numpy as np

S = 8          # symbols at a place
SPREAD = 0.01  # the round's halt: the face's change in a round under this many nats (largest symbol)


def centred(z):
    return z - z.mean(axis=-1, keepdims=True)


def draw_place(rng):
    """Habit and evidence faces over S symbols with a disagreement of 1 to 4 bits on the written symbol 0."""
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
    sf, sv = rng.uniform(0.2, 1.0, 2)  # each receiver's own spread
    return centred(zf), centred(zv), 1.0 / sf, 1.0 / sv


def part_a(rng, places=200, rounds=10_000, damped_rounds=500):
    fired_undamped = 0
    amp_ratio = []
    fired_damped = 0
    damped_err = []
    damped_rounds_used = []
    for _ in range(places):
        lf, lv, wf, wv = draw_place(rng)
        meet = (wf * lf + wv * lv) / (wf + wv)

        def round_(x):
            # the place's input is its receivers' meet plus its own news from the pass before (weight one)
            return meet + (-x)

        fixed = meet / 2.0  # x = meet - x
        x = centred(rng.normal(0.0, 1.0, S))
        first = np.abs(x - fixed).max()
        fired = False
        for t in range(rounds):
            nx = round_(x)
            if np.abs(nx - x).max() < SPREAD:
                fired = True
                break
            x = nx
        fired_undamped += fired
        amp_ratio.append(np.abs(x - fixed).max() / first)

        # damped: the step taken is 1/(1 + heat) of the round's move; the heat is charged by the move (in units of
        # the halt's spread, squared, scaled by the spread squared so it reads in nats^2) and leaks a tenth a round
        x = centred(rng.normal(0.0, 1.0, S))
        heat = 0.0
        fired = False
        for t in range(damped_rounds):
            move = round_(x) - x
            step = move / (1.0 + heat)
            x = x + step
            heat = 0.9 * heat + float((move ** 2).sum())
            if np.abs(step).max() < SPREAD:
                fired = True
                damped_rounds_used.append(t + 1)
                break
        fired_damped += fired
        damped_err.append(np.abs(x - fixed).max())
    return {
        "undamped_halts_fired": fired_undamped,
        "undamped_amplitude_ratio_min": float(np.min(amp_ratio)),
        "undamped_amplitude_ratio_max": float(np.max(amp_ratio)),
        "damped_halts_fired": fired_damped,
        "damped_rounds_median": float(np.median(damped_rounds_used)) if damped_rounds_used else None,
        "damped_rounds_max": int(np.max(damped_rounds_used)) if damped_rounds_used else None,
        "damped_err_max": float(np.max(damped_err)),
    }


def heat(x, lf, lv, wf, wv):
    return float(wf * ((x - lf) ** 2).sum() + wv * ((x - lv) ** 2).sum())


def part_b(rng, places=200, rounds=10_000):
    dist = []
    heat_err = []
    heat_drift = []
    rhos = []
    for _ in range(places):
        lf, lv, wf, wv = draw_place(rng)
        meet = (wf * lf + wv * lv) / (wf + wv)
        eta = 1.0 / (2.0 * 10.0)  # one rate for every place; the largest w_F + w_V is 10
        rho = 1.0 - eta * (wf + wv)
        rhos.append(rho)
        x = centred(rng.normal(0.0, 1.0, S))
        for t in range(rounds):
            nx = x + eta * (wf * (lf - x) + wv * (lv - x))  # Kirchhoff's current law at the place, relaxed
            if np.abs(nx - x).max() < SPREAD:
                x = nx
                break
            x = nx
        dist.append(np.abs(x - meet).max())
        h = heat(x, lf, lv, wf, wv)
        h_formula = wf * wv / (wf + wv) * float(((lf - lv) ** 2).sum())
        heat_err.append(abs(h - h_formula) / h_formula)
        # further rounds: the heat at the meet does not move
        y = x.copy()
        for t in range(1000):
            y = y + eta * (wf * (lf - y) + wv * (lv - y))
        heat_drift.append(abs(heat(y, lf, lv, wf, wv) - h) / h)
    return {
        "meet_dist_max": float(np.max(dist)),
        "meet_dist_median": float(np.median(dist)),
        "share_within_0.001": float(np.mean(np.array(dist) <= 1e-3)),
        "rho_range": (float(np.min(rhos)), float(np.max(rhos))),
        "heat_rel_err_max": float(np.max(heat_err)),
        "heat_drift_after_1000_rounds_max": float(np.max(heat_drift)),
    }


def part_c(rng, places=200, eps=0.1):
    ratios = []
    passes_to_hundredth = []
    for _ in range(places):
        lf, lv, wf, wv = draw_place(rng)
        h0 = None
        for p in range(200):
            meet = (wf * lf + wv * lv) / (wf + wv)
            h = heat(meet, lf, lv, wf, wv)
            if h0 is None:
                h0 = h
            else:
                ratios.append(h / hprev)
            if h <= h0 / 100.0:
                passes_to_hundredth.append(p)
                break
            hprev = h
            lf = lf + eps * (meet - lf)
            lv = lv + eps * (meet - lv)
    return {
        "heat_ratio_per_pass_min": float(np.min(ratios)),
        "heat_ratio_per_pass_max": float(np.max(ratios)),
        "expected": (1 - eps) ** 2,
        "passes_to_hundredth": sorted(set(passes_to_hundredth)),
    }


def square_defect(f):
    d = f - f.mean(axis=1, keepdims=True) - f.mean(axis=0, keepdims=True) + f.mean()
    return float((d ** 2).mean())


def part_d(seed, leak, n=23, shown_share=0.35, rate=0.05, steps=30_000, log_every=100):
    rng = np.random.default_rng(seed)
    x = rng.normal(0.0, 1.0, n)
    y = rng.normal(0.0, 1.0, n)
    target = x[:, None] + y[None, :]
    mask = rng.random((n, n)) < shown_share
    shown = mask.sum()
    p = np.zeros(n)
    q = np.zeros(n)
    U = rng.normal(0.0, 1.0, (n, n))
    W = rng.normal(0.0, 1.0, (n, n))
    log = []
    for t in range(steps + 1):
        f = p[:, None] + q[None, :] + U @ W.T
        r = f - target
        if t % log_every == 0:
            shown_loss = float((r[mask] ** 2).mean())
            unshown = float((r[~mask] ** 2).mean())
            log.append((t, shown_loss, unshown, square_defect(f)))
        G = 2.0 * mask * r / shown
        gp, gq, gU, gW = G.sum(1), G.sum(0), G @ W, G.T @ U
        p = (1 - leak) * p - rate * gp
        q = (1 - leak) * q - rate * gq
        U, W = (1 - leak) * U - rate * gU, (1 - leak) * W - rate * gW
    return np.array(log)


def read_d(log):
    t, shown, unshown, sq = log.T
    start = shown[0]
    below = np.nonzero(shown < start / 1000.0)[0]
    out = {"shown_start": float(start), "shown_end": float(shown[-1]), "unshown_end": float(unshown[-1]),
           "square_defect_end": float(sq[-1]), "shown_min": float(shown.min())}
    if len(below) == 0:
        out["entered_phase"] = False
        return out
    k = below[0]
    out.update({
        "entered_phase": True,
        "phase_start_step": int(t[k]),
        "unshown_at_phase_start": float(unshown[k]),
        "unshown_fall": float(unshown[k] / unshown[-1]),
        "shown_spread_decades": float(np.log10(shown[k:].max() / shown[k:].min())),
        "corr_log_square_log_unshown": float(np.corrcoef(np.log(sq[k:]), np.log(unshown[k:]))[0, 1]),
        "unshown_end_over_phase_start": float(unshown[-1] / unshown[k]),
    })
    return out


def part_a2(rng, places=200, rounds=500):
    """A′: the heat is charged by the turn (the reversal of consecutive moves), and the halt reads the round's move."""
    fired = 0
    err = []
    used = []
    for _ in range(places):
        lf, lv, wf, wv = draw_place(rng)
        meet = (wf * lf + wv * lv) / (wf + wv)
        fixed = meet / 2.0
        x = centred(rng.normal(0.0, 1.0, S))
        heat = 0.0
        last = None
        ok = False
        for t in range(rounds):
            move = (meet - x) - x
            if np.abs(move).max() < SPREAD:
                ok = True
                used.append(t)
                break
            if last is not None:
                cos = float(move @ last) / (np.linalg.norm(move) * np.linalg.norm(last))
                heat = 0.9 * heat + max(0.0, -cos)
            x = x + move / (1.0 + heat)
            last = move
        fired += ok
        err.append(np.abs(x - fixed).max())
    return {"halts_fired": fired, "err_max": float(np.max(err)),
            "rounds_median": float(np.median(used)) if used else None, "rounds_max": int(np.max(used)) if used else None}


def part_b2(rng, places=200, rounds=10_000):
    """B′: the halt reads the place's own contraction from its last two changes."""
    dist = []
    heat_err = []
    used = []
    for _ in range(places):
        lf, lv, wf, wv = draw_place(rng)
        meet = (wf * lf + wv * lv) / (wf + wv)
        eta = 1.0 / (2.0 * 10.0)
        x = centred(rng.normal(0.0, 1.0, S))
        last = None
        for t in range(rounds):
            nx = x + eta * (wf * (lf - x) + wv * (lv - x))
            change = np.abs(nx - x).max()
            x = nx
            if last is not None and last > 0:
                rho = min(change / last, 0.999)
                if change * rho / (1.0 - rho) < SPREAD:
                    used.append(t + 1)
                    break
            last = change
        dist.append(np.abs(x - meet).max())
        h = heat(x, lf, lv, wf, wv)
        h_formula = wf * wv / (wf + wv) * float(((lf - lv) ** 2).sum())
        heat_err.append(abs(h - h_formula) / h_formula)
    return {"meet_dist_max": float(np.max(dist)), "share_within_spread": float(np.mean(np.array(dist) <= SPREAD)),
            "heat_rel_err_max": float(np.max(heat_err)), "rounds_median": float(np.median(used)),
            "rounds_max": int(np.max(used))}


if __name__ == "__main__":
    rng = np.random.default_rng(20261201)
    print("A", part_a(rng))
    print("B", part_b(rng))
    print("C", part_c(rng))
    for leak in (0.003, 0.0):
        print("D leak", leak, read_d(part_d(7, leak)))
    # the arms re-derived after the first read (GUESSES.md, second section); fresh draws from their own seed
    rng2 = np.random.default_rng(20261202)
    print("A2", part_a2(rng2))
    print("B2", part_b2(rng2))
    log = part_d(7, 0.0003)
    print("D2 leak", 0.0003, read_d(log))
    print("D2 rows: step, shown loss, unshown error, square defect on her own outputs")
    for row in log:
        if int(row[0]) in (0, 300, 1000, 3000, 6000, 10000, 20000, 30000):
            print("  %6d  %.4g  %.4g  %.4g" % tuple(row))
