"""Use Python 3.10+. Exercises reader mechanics on fixtures only."""

from math import isclose, log2
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
import exchange_panel as e
import forecast_splits as f


def bad(fn):
    try:
        fn()
    except ValueError:
        return
    raise AssertionError("should have rejected this receipt")


with TemporaryDirectory() as d:
    table = Path(d) / "table"
    err = Path(d) / "err"
    text = bytearray()
    trace = []
    for k, c, q, v, n, y in e.panel():
        text.extend(b"\t".join([k.encode(), q, b"TSV is ignored", y]) + b"\n")
        raw = e.target(c[0], c[3], c[4]) + b" Next word."
        trace.append("gauge octets=" + k + " " + raw.hex() + "\n")
        weights = [64] * len(y)
        if v == c[3]:
            weights[0] *= 2
        if n == c[4]:
            weights[len(e.RETURN[v])] *= 4
        trace.append("gauge choices=" + k + " " + " ".join(f"{w}/{w}" for w in weights) + "\n")
    table.write_bytes(text)

    def read(t):
        err.write_text("".join(t))
        return e.read(table, err)

    writes, prices = read(trace)
    assert e.scores(writes)["complete_quartets"] == 16
    for column, kind, count, v in e.contrasts(prices):
        assert v == {"operator": 2, "partner": 4, "stop": 0}[kind] and sum(count.values()) == 32
    bad(lambda: read(trace[:-1]))
    bad(lambda: read(trace + trace[:1]))
    bad(
        lambda: read(
            trace[:2] + [trace[2].split()[0] + " " + b"changed secret target".hex() + "\n"] + trace[3:]
        )
    )
    bad(lambda: read(trace[:3] + [trace[3].replace("128/128", "128/127")] + trace[4:]))
    bad(lambda: read(trace[:1] + [trace[1].replace("128/128", "128/999999999999")] + trace[2:]))
    prices[(0, 0, 0, 0, 0), 0, 0][-1] = (1, 0)
    assert list(e.contrasts(prices))[-1][2]["match_zero"] == 1
print(
    "reader test passed (generated control values only), including prices, zero arcs, duplicate rows, truncated rows, width limits, hidden-target drift"
)
# Independent sequential update vs the prefix ratio used for price.
data = {(j, i): b"abcadadabcd" + bytes([j, i]) * 4 for j, i in product(range(5), range(3))}
prompts = {(j, i): x[::-1] for (j, i), x in data.items()}
for order in [1, 2]:
    r = f.latent(data, prompts, order, 0, "full")
    for (j, i), b in data.items():
        base, spec = f.counts_of(f.contexts(data, order), 0, skip=i)
        history = prompts[j, i]
        weights = [0.5] + [0.1] * 5

        def update(h, x, weights):
            laws = f.probabilities(base, spec, h, x)
            obs = sum(w * p for w, p in zip(weights, laws))
            return [w * p / obs for w, p in zip(weights, laws)], log2(obs / laws[0])

        for t in range(order, len(history)):
            weights, _ = update(history[t - order : t], history[t], weights)
        a = weights
        m = [(w + v) / 2 for w, v in zip(weights, [0.5] + [0.1] * 5)]
        inherited = blended = 0
        for x in b:
            prefix = history[-order:]
            a, g = update(prefix, x, a)
            m, k = update(prefix, x, m)
            inherited += g
            blended += k
            history += bytes([x])
        assert isclose(inherited, r[j, i][3], abs_tol=1e-10)
        assert isclose(blended, r[j, i][-2], abs_tol=1e-10)
print("sequential equivalence passed for all inherited and blended test rows")
