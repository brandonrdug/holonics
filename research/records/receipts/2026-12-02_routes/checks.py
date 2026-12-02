"""Two routes explain a moved set's first item: her face's symbol route (one entry a symbol) and the place operator's class
store (one entry every set reaches). Which one the comparison credits, under a leak, under fresh sets, and under a rate that is the
store's own uncertainty. Guesses fixed in GUESSES.md (05:48 UTC, before this file was written). Synthetic only; no state of the
machine is read.

An entry moves each section by its rate times the summed covector of the rows that reached it over the section's rows (8), so a bias
at the line's rate 2^-12 moves at most 2^-12 a section: 0.44 bits in 1,800 sections, as the lead read.
"""

import numpy as np

ROWS = 8
LINE = 2.0 ** -12
MOVED, FRESH = 40, 30
HELD = 4.0  # nats the symbol route already holds on a moved set's first item


def sig(x):
    return 1.0 / (1.0 + np.exp(-x))


def run(T, leak=0.0, fresh_share=0.0, own_gain=False, seed=1, reads=(1800, 10000, 40000)):
    rng = np.random.default_rng(seed)
    a = np.zeros(MOVED + FRESH)
    a[:MOVED] = HELD
    b = 0.0
    P = 1.0  # the newborn store's own uncertainty, nats squared
    out = {}
    for t in range(1, T + 1):
        fresh = rng.random(ROWS) < fresh_share
        sym = np.where(fresh, MOVED + rng.integers(0, FRESH, ROWS), rng.integers(0, MOVED, ROWS))
        m = a[sym] + b
        p = sig(m)
        r = 1.0 - p
        np.add.at(a, sym, LINE * r / ROWS)
        if own_gain:
            for k in range(ROWS):  # one Laplace step of a single bias per row: gain = its own variance
                b += P * r[k]
                P = 1.0 / (1.0 / P + p[k] * (1.0 - p[k]))
        else:
            b += LINE * r.sum() / ROWS
        if leak:
            a *= 1.0 - leak
            b *= 1.0 - leak
        if t in reads:
            out[t] = {"b_unseen_margin": round(float(b), 3), "unseen_p": round(float(sig(b)), 3),
                      "moved_margin": round(float(np.mean(a[:MOVED]) + b), 3),
                      "fresh_margin": round(float(np.mean(a[MOVED:]) + b), 3)}
    return out


if __name__ == "__main__":
    print("R1 line as it stands", run(40000))
    print("R2 leak 2^-14", run(40000, leak=2.0 ** -14))
    print("R3 fresh sets, line rate", run(40000, fresh_share=0.5))
    print("R4 fresh sets, own gain", run(10000, fresh_share=0.5, own_gain=True, reads=(100, 1800, 10000)))
    print("R5 moved sets only, own gain", run(10000, own_gain=True, reads=(100, 1800, 10000)))
