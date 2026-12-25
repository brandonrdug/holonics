"""What part of a fitted source split predicts other passages?
Use the 5-source, 16-rows-per-source public panel, with its original order and held targets.
Run with Python 3.10+. Does not read learner state or call the writer.
"""

import argparse
from collections import Counter, defaultdict
from math import log2, fsum
from pathlib import Path

DOMAINS = ("books", "science", "code", "math", "wiki")


def public_rows(path, field=2):
    rows = {}
    for line in Path(path).read_bytes().split(b"\n"):
        if not line:
            continue
        parts = line.split(b"\t")
        if len(parts) != 3:
            raise ValueError("expected key, prompt and target")
        key, raw = parts[0], parts[field]
        kind, _, number = key.decode("ascii").partition(":")
        if kind not in DOMAINS:
            continue
        idx = DOMAINS.index(kind), int(number)
        if idx in rows:
            raise ValueError("duplicate observation")
        if len(raw.replace(b"\\n", b"\n").replace(b"\\t", b"\t")) < 3:
            raise ValueError("too short for a second-order observation")
        rows[idx] = raw.replace(b"\\n", b"\n").replace(b"\\t", b"\t")
    folds = sorted({i for _, i in rows})
    if len(folds) < 2 or len(rows) != len(folds) * len(DOMAINS):
        raise ValueError("require one passage per source and fold")
    return rows


def contexts(rows, order):
    result = {}
    for loc, ref in rows.items():
        counts = defaultdict(Counter)
        for i in range(order, len(ref)):
            counts[ref[i - order : i]][ref[i]] += 1
        result[loc] = counts
    return result


def counts_of(data, shift, skip=None):
    pooled, split = defaultdict(Counter), defaultdict(Counter)
    for (source, idx), row in data.items():
        if idx == skip:
            continue
        cell = (source + idx * shift) % len(DOMAINS)
        for h, c in row.items():
            pooled[h].update(c)
            split[h, cell].update(c)
    return pooled, split


def fitted(data, order, shift):
    """Instrument 3A. A hub below its count threshold contributes zero."""
    pool, cells = counts_of(data, shift)
    n = sum(c.total() for c in pool.values())
    terms = []
    for (h, _), c in cells.items():
        tot, group = pool[h].total(), c.total()
        if tot < (40 if order == 1 else 25):
            continue
        for x, k in c.items():
            terms.append(k * log2(k * tot / (group * pool[h][x])))
    return n, fsum(terms) / n


def forecast(data, order, shift, scale=1):
    """Hide all passages with the same ordinal. Price a split only where
    TRAINING counts meet the same threshold. The two levels each assign
    one backoff count per distinct exit. The root escapes to uniform bytes.
    """
    gains = {}
    by = defaultdict(float)
    for i in sorted({i for _, i in data}):
        pool, cells = counts_of(data, shift, skip=i)
        for j in range(len(DOMAINS)):
            cell = (j + i * shift) % len(DOMAINS)
            g = []
            for h, observed in data[j, i].items():
                base, side = pool[h], cells[h, cell]
                n, m = base.total(), side.total()
                if n < (40 if order == 1 else 25) or not m:
                    continue
                escape = scale * len(side)
                for x, k in observed.items():
                    mix = (base[x] + len(base) / 256) / (n + len(base))
                    rich = (side[x] + escape * mix) / (m + escape)
                    gain = k * log2(rich / mix)
                    by[h] += gain
                    g.append(gain)
            gains[j, i] = fsum(g)
    return gains, by


def show(rows):
    for order in (1, 2):
        data = contexts(rows, order)
        print("order", order, "rows", len(rows))
        for shift in range(len(DOMAINS)):
            n, fit = fitted(data, order, shift)
            gains, by = forecast(data, order, shift)
            print(
                "shift",
                shift,
                "positions",
                n,
                "fit_mbit",
                round(1000 * fit, 2),
                "held_mbit",
                round(1000 * fsum(gains.values()) / n, 2),
                "positive_rows",
                sum(g > 0 for g in gains.values()),
            )
            if shift:
                continue
            print("  held by source (millibits per source byte)")
            for j, kind in enumerate(DOMAINS):
                gain = fsum(s for (d, _), s in gains.items() if d == j)
                mass = sum(len(y) - order for (d, _), y in rows.items() if d == j)
                print(" ", kind, round(gain * 1000 / mass, 2))
            print("  gains (millibits per byte) with half, standard, double, quadruple backoff")
            print(
                " ",
                [
                    round(1000 * fsum(forecast(data, order, shift, k)[0].values()) / n, 2)
                    for k in (0.5, 1, 2, 4)
                ],
            )
            print(
                "  most and least helpful hubs (bits)",
                [(h, round(by[h], 2)) for h in sorted(by, key=by.get)[-5:][::-1]],
                [(h, round(by[h], 2)) for h in sorted(by, key=by.get)[:5]],
            )


def probabilities(pool, cells, h, x):
    """Likelihood of x under a common distribution and each of five
    alternatives. A specialist spends half its budget on the common law.
    The class index is unavailable at prediction time.
    """
    base = pool[h]
    n = base.total()
    d = len(base)
    p = (base[x] + d / 256) / (n + d) if n else 1 / 256
    out = [p]
    for group in range(len(DOMAINS)):
        counts = cells[h, group]
        k, m = len(counts), counts.total()
        local = (counts[x] + k * p) / (m + k) if m else p
        out.append((p + local) / 2)
    return out


def expert_logs(pool, cells, text, order):
    logs = [0.0] * (len(DOMAINS) + 1)
    reset = 0.0
    for i in range(order, len(text)):
        values = probabilities(pool, cells, text[i - order : i], text[i])
        reset += log2((values[0] + fsum(values[1:]) / len(DOMAINS)) / 2)
        for j, p in enumerate(values):
            logs[j] += log2(p)
    return logs, reset


def mass(logs):
    top = max(logs)
    return top + log2(fsum(2 ** (v - top) for v in logs))


def joint(x, y):
    return [a + b for a, b in zip(x, y, strict=True)]


def latent(rows, prompts, order, shift, mode):
    """Out-of-fold price on each continuation, with an unlabelled
    mixture updated only after each event. In 'piece' mode the context
    resets between prompt and continuation. In 'full' mode the first
    continuation event can depend on the prompt's last characters.
    """
    data = contexts(rows, order)
    weights = [-1.0] + [-1.0 - log2(len(DOMAINS))] * len(DOMAINS)
    receipt = {}
    for i in sorted({i for _, i in rows}):
        pool, cells = counts_of(data, shift, skip=i)

        def evidence(text):
            return expert_logs(pool, cells, text, order)

        beliefs = [joint(weights, evidence(prompts[j, i])[0]) for j in range(len(DOMAINS))]
        for j in range(len(DOMAINS)):
            start = prompts[j, i][-order:] if mode == "full" else b""
            logs, reset = evidence(start + rows[j, i])

            def gain(prior):
                return mass(joint(prior, logs)) - mass(prior) - logs[0]

            aligned = gain(beliefs[j])
            exchanges = [gain(v) for m, v in enumerate(beliefs) if m != j]
            # At the section, split between keeping this posterior and
            # starting afresh. Normalize ONCE over the two path measures.
            cold = gain(weights)

            def handoff(carried):
                result = mass([cold, carried]) - 1
                assert max(cold, carried) - 1.0000001 <= result <= max(cold, carried) + 1e-7
                return result

            receipt[j, i] = (
                len(start + rows[j, i]) - order,
                -logs[0],
                gain(weights),
                aligned,
                fsum(exchanges) / len(exchanges),
                logs[1 + (j + i * shift) % len(DOMAINS)] - logs[0],
                reset - logs[0],
                handoff(aligned),
                fsum(map(handoff, exchanges)) / len(exchanges),
            )
            assert cold >= -1.0000001 and receipt[j, i][-2] >= -2.0000001
    return receipt


def summary(rows, prompts):
    print("Latent source. Savings in millibits per continuation byte vs pooled.")
    print(
        "order mode shift n base_bits/B cold aligned exchanged given_class reset_each handoff handoff_exchanged positive_vs_cold"
    )
    for order in (1, 2):
        for mode in ["piece", "full"]:
            for shift in range(len(DOMAINS)) if mode == "full" else [0]:
                r = latent(rows, prompts, order, shift, mode)

                def line(which):
                    n, base, *prices = [fsum(v) for v in zip(*which)]
                    return (
                        int(n),
                        round(base / n, 4),
                        *[round(1000 * x / n, 2) for x in prices],
                        sum(a > c for _, _, c, a, *_ in which),
                    )

                print(order, mode, shift, *line(list(r.values())))
                if shift == 0 and mode == "full":
                    for j, name in enumerate(DOMAINS):
                        print(" ", name, *line([v for (src, _), v in r.items() if src == j]))


def frozen(train, rows, prompts):
    """Fixed laws on the first panel. Use a second panel only to update
    each passage's private shares. Compare identical targets at identical
    local contexts under every admissible donor of the relevant class.
    """
    print("Fixed tables, new passages. Positive values are savings vs pooled, millibits/B.")
    print(
        "order group bytes pooled_bits/B reset cold aligned within across split_aligned split_within split_across wins_vs_within"
    )
    weights = [-1.0] + [-1.0 - log2(len(DOMAINS))] * len(DOMAINS)
    for order in (1, 2):
        pool, cells = counts_of(contexts(train, order), 0)

        def evidence(text):
            return expert_logs(pool, cells, text, order)

        beliefs = {k: joint(weights, evidence(q)[0]) for k, q in prompts.items()}
        results = {}
        for (j, i), t in rows.items():
            logs, reset = evidence(prompts[j, i][-order:] + t)

            def gain(w):
                return mass(joint(w, logs)) - mass(w) - logs[0]

            cold = gain(weights)
            g = {k: gain(b) for k, b in beliefs.items()}
            own = g[j, i]

            def split(a):
                return mass([a, cold]) - 1

            same = [v for (m, n), v in g.items() if m == j and n != i]
            other = [v for (m, n), v in g.items() if m != j]

            def avg(a):
                return fsum(a) / len(a)

            results[j, i] = (
                len(t),
                -logs[0],
                reset - logs[0],
                cold,
                own,
                avg(same),
                avg(other),
                split(own),
                avg(list(map(split, same))),
                avg(list(map(split, other))),
            )
            assert split(own) >= max(cold, own) - 1.0000001
        for name in ("all",) + DOMAINS:
            group = [v for (j, _), v in results.items() if name == "all" or name == DOMAINS[j]]
            n, price, *gains = [fsum(t) for t in zip(*group)]
            print(
                order,
                name,
                int(n),
                round(price / n, 5),
                *[round(1000 * g / n, 2) for g in gains],
                sum(row[4] > row[5] for row in group),
            )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("panel")
    parser.add_argument("--next", help="only score a second panel using frozen tables from the first")
    args = parser.parse_args()
    rows = public_rows(args.panel)
    if args.next:
        frozen(rows, public_rows(args.next), public_rows(args.next, 1))
    else:
        show(rows)
        summary(rows, public_rows(args.panel, 1))
