#!/usr/bin/env -S python3 -I
"""A ruler on the host: does her read at her act's first place tell one move from another?

Usage: python3 tools/act_read_ruler.py READS [plant]
       python3 tools/act_read_ruler.py READS transfer [plant]
       python3 tools/act_read_ruler.py READS question

READS is `athena host complete-language read-act-reads`'s output (a row's label, then her read at her act's first place, `D` integers).
For each pair of row kinds named below (a reversal against a copy of the same set, and every move against the arithmetic), a least-squares
read is fitted on the even rows of the two kinds (target +1 and -1, the read's coordinates centred and scaled by the fit half's own spread,
a ridge of one part in a thousand of the trace) and read on the odd rows: the share of held rows whose sign the fit names, and the margin
(the held rows' mean of target times fit, over the fit's held spread). With `plant`, each row's first coordinate is set to its target times
its own column's spread before the fit, and the ruler must name every pair (rule 11: a ruler's null is held to a planted law). A reading:
nothing is trained. With `transfer`, the read is fitted on the reversals against the copies of the sets her mix moves (capitals, digits,
brackets) and read on the lowercase letters', which no move of her mix holds: whether what her mix teaches her state about a reversal
reaches a set it never moved (the share named by sign, the share of reversal-copy pairs the fit orders, half the gap between the two
kinds' means and the held rows' offset, in the fit's units where the fitted kinds stand at +1 and -1).

Why (the lead, December 2): GUESS_F20's prior relative to her act fell at every centre, one log-weight a centre over every act (sums,
products, copies, sentences), a reversal's share of the acts too small to lift it; a centre read from her state there needs her state to
tell a reversal from a copy before a part reads it (the guide's rule: a premise is a presence at the consumer, read before the build).
"""
import sys

import numpy as np


def load(path, at=None):
    rows = {}
    for line in open(path):
        label, values = line.rstrip("\n").split("\t")
        place = label.split("@")[1] if "@" in label else None
        if place != at:
            continue
        kind = ":".join(label.split("@")[0].split(":")[:2])
        rows.setdefault(kind, []).append(np.array([float(v) for v in values.split()]))
    return rows


def pair(rows, a, b, plant):
    xa, xb = rows.get(a, []), rows.get(b, [])
    if not xa or not xb:
        return None
    x = np.array(xa + xb)
    y = np.array([1.0] * len(xa) + [-1.0] * len(xb))
    idx = np.arange(len(y))
    fit, held = idx % 2 == 0, idx % 2 == 1
    if plant:
        x = x.copy()
        x[:, 0] = y * (x[fit, 0].std() + 1.0)
    mu, sd = x[fit].mean(axis=0), x[fit].std(axis=0) + 1e-9
    z = (x - mu) / sd
    a_ = np.hstack([z, np.ones((len(y), 1))])
    g = a_[fit].T @ a_[fit]
    g += np.eye(g.shape[0]) * (np.trace(g) / g.shape[0]) * 1e-3
    w = np.linalg.solve(g, a_[fit].T @ y[fit])
    p = a_[held] @ w
    share = float(np.mean(np.sign(p) == y[held]))
    margin = float(np.mean(y[held] * p) / (p.std() + 1e-9))
    return share, margin, int(held.sum())


def fit_read(xf, yf, xh, yh, plant):
    if plant:
        xf, xh = xf.copy(), xh.copy()
        xf[:, 0] = yf * (xf[:, 0].std() + 1.0)
        xh[:, 0] = yh * (xf[:, 0].std() + 1.0)
    mu, sd = xf.mean(axis=0), xf.std(axis=0) + 1e-9
    af = np.hstack([(xf - mu) / sd, np.ones((len(yf), 1))])
    ah = np.hstack([(xh - mu) / sd, np.ones((len(yh), 1))])
    g = af.T @ af
    g += np.eye(g.shape[0]) * (np.trace(g) / g.shape[0]) * 1e-3
    w = np.linalg.solve(g, af.T @ yf)
    p = ah @ w
    pos, neg = p[yh > 0], p[yh < 0]
    ordered = float(np.mean(pos[:, None] > neg[None, :])) if len(pos) and len(neg) else 0.0
    return float(np.mean(np.sign(p) == yh)), float(np.mean(yh * p) / (p.std() + 1e-9)), len(yh), ordered, float(pos.mean() - neg.mean()) / 2, float(p.mean())


def transfer(rows, plant):
    seen = ("capitals", "digits", "brackets")
    xf = [v for s in seen for v in rows.get(f"terrain:reverse-{s}", [])] + [v for s in seen for v in rows.get(f"terrain:copy-{s}", [])]
    yf = [1.0] * sum(len(rows.get(f"terrain:reverse-{s}", [])) for s in seen) + [-1.0] * sum(len(rows.get(f"terrain:copy-{s}", [])) for s in seen)
    xh = rows.get("terrain:reverse-lowercase", []) + rows.get("terrain:copy-lowercase", [])
    yh = [1.0] * len(rows.get("terrain:reverse-lowercase", [])) + [-1.0] * len(rows.get("terrain:copy-lowercase", []))
    if not xf or not xh:
        return
    r = fit_read(np.array(xf), np.array(yf), np.array(xh), np.array(yh), plant)
    print(f"ACT_READ_TRANSFER fit=reverse-against-copy of {','.join(seen)} read=lowercase held={r[2]} named={r[0]:.3f} margin={r[1]:.2f} pairs_ordered={r[3]:.3f} half_gap={r[4]:.2f} offset={r[5]:.2f}{' planted' if plant else ''}")


def main(argv):
    if not argv:
        print(__doc__)
        return 2
    if len(argv) > 1 and argv[1] == "question":
        # the transfer read at each of the question's places (read-act-reads ... question=K), then at the act's first place
        places = sorted({line.split("\t")[0].split("@")[1] for line in open(argv[0]) if "@" in line.split("\t")[0]}, key=int)
        for at in places + [None]:
            print(f"AT {'act' if at is None else 'question place ' + at}", end=" ")
            transfer(load(argv[0], at), False)
        return 0
    rows = load(argv[0])
    if len(argv) > 1 and argv[1] == "transfer":
        transfer(rows, len(argv) > 2 and argv[2] == "plant")
        return 0
    plant = len(argv) > 1 and argv[1] == "plant"
    pairs = [(f"terrain:reverse-{s}", f"terrain:copy-{s}") for s in ("lowercase", "capitals", "digits", "brackets")]
    pairs += [(f"terrain:reverse-{s}", "terrain:sum") for s in ("lowercase", "capitals")]
    pairs += [("terrain:close-lowercase", "terrain:copy-lowercase")]
    for a, b in pairs:
        r = pair(rows, a, b, plant)
        if r is not None:
            print(f"ACT_READ {a} against {b} held={r[2]} named={r[0]:.3f} margin={r[1]:.2f}{' planted' if plant else ''}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
