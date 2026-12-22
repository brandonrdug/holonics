"""Price a face_read trace against an existing Athena panel.

build/face_read INSTANCE/state selected.tsv > choices
python3 tools/face_report.py REPORT choices

The selected rows must be the original priced input rows, in any order.
This measures supplied paths. Neither mixture changes the native writer.
The fixed control spends the same initial share at every decision. The
path version computes the odds of one upper reading for the whole episode.
"""

import csv
from collections import Counter
from functools import lru_cache
from math import prod
from pathlib import Path
import sys

from athena_checkpoint import writing_cost
from reads import FRACTION

W = 1 << 32
UNIT = 1 << FRACTION
NAMES = ("issued", "retain", "release", "event", "reset", "path",
         "occupied", "time-reset", "time-path", "both")
price = lru_cache(maxsize=1 << 17)(writing_cost)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def combine(m, n, p, q):
    """Cumulative boundaries of the two physical partitions, in port order."""
    lo, a = p
    start, b = q
    v = m + n
    require(v > 0 and min(m, n) >= 0, "empty posterior")
    before = m * lo + n * start
    after = before + m * a + n * b
    cells = after // v - before // v
    require(min(a, b) <= cells <= max(a, b), "a width outside its two readings")
    return cells


def evaluate(trace, baseline, counts):
    require(len(trace) == len(baseline), "unequal lengths")
    rows = []
    prev = age = grant = 0
    stopped = False
    for fields, receipt in zip(trace, baseline, strict=True):
        (flow, lo, base, episode, step, k, paths, left, ev, lower, occ, keep, drop,
         full, mixed, joint) = fields
        require((flow, base) == receipt, "issued width differs from the original")
        require(0 <= k <= W and all(0 <= l <= l + b <= W
                for l, b in ((lo,base), (left,ev), (lower,occ), (full,drop), (mixed,joint))), "bad interval")
        require(0 <= keep <= W and 0 <= drop <= W, "bad control")
        require(all(bool(x) == bool(flow) for x in (base, ev, occ, keep, drop, joint)), "changed support")
        if step == 1:
            require(episode == prev + 1 and k > 0, "a repeated entrance")
            prev, grant, stopped = episode, k, False
            exposure = [(W-k, k)] * 3
            counts["episodes"] += 1
            counts["initial_cells"] += k
            counts["full"] += k == W
        elif step:
            require(step == age+1 and episode == prev and k == grant and age, "broken episode")
        else:
            require(not k and not paths and episode == prev and (lo, base) == (left,ev) == (lower,occ),
                    "an offer outside its episode")
            require((full, drop) == (mixed, joint), "an extra joint offer")
        age = step
        values = [base, keep, drop]
        require(not step or not stopped, "an exhausted episode continued")
        if step:
            require(paths > 0, "missing alternatives")
            counts["positions"] += 1
            counts["changed_event"] += ev != base
            counts["changed_time"] += occ != ev
        counts["zero"] += base == 0
        for i, other in enumerate(((left, ev), (lower, occ), (mixed, joint))):
            raw = other[1]
            p = (full, drop) if i == 2 else (lo, base)
            if not step:
                values.extend([drop] if i == 2 else [base]*3)
                continue
            m, n = exposure[i]
            reset = combine(W-k, k, p, other)
            once = combine(m, n, p, other)
            values.extend((once,) if i==2 else (raw, reset, once))
            if step == 1:
                require(once == reset, "unequal start")
            counts["changed_"+("path", "time_path", "both")[i]] += once != p[1]
            # The observed outcome enters only after measuring its intervals.
            exposure[i] = m * p[1], n * raw
        if step and not base:
            counts["censored"] += 1
            stopped = True
        rows.append(tuple(values))
    return rows


def read(report, trace):
    reference = {}
    with (report/"ask.err").open("rb") as f:
        for row in f:
            if row.startswith(b"gauge choices="):
                key, *v = row.split(b"=", 1)[1].split()
                name = key.decode("ascii")
                require(name not in reference, "duplicate native receipt")
                reference[name] = [tuple(map(int, x.split(b"/"))) for x in v]
    with (report/"full.tsv").open() as f:
        marked = {r["row"]: int(r["text_overlap"]) for r in csv.DictReader(f, delimiter="\t")
                  if r["side"] == "reference"}
    require(reference and reference.keys() == marked.keys(), "missing reference coverage")
    results, count = {}, Counter()
    with trace.open() as f:
        for row in f:
            name, *v = row.split()
            require(name in reference and name not in results and v, "unexpected trace")
            results[name] = evaluate([tuple(map(int, t.split(","))) for t in v], reference[name], count)
    require(results.keys() == reference.keys(), "incomplete trace")
    return results, marked, count


def product(values):
    if len(values) <= 32:
        return prod(values)
    mid = len(values) // 2
    return product(values[:mid]) * product(values[mid:])


def evidence(cells):
    # Cancel the common 256 in the native octet price numerators.
    return (W // 256 - 1) * cells + W // 256


def mb(fixed_bits, n):
    return f"{1000*fixed_bits/(n*UNIT):.6f}"


def emit(results, marked):
    costs = {}
    for key, rows in results.items():
        costs[key] = [(sum(map(price, v)), product(list(map(evidence, v))))
                      for v in zip(*rows, strict=True)]
    print("scope", "arm", "against", "rows", "bytes", "mb_per_byte", "saving_mb", "wins",
          "ties", "losses", "worst", "best", sep="\t")
    def score(group, keys, arm, against):
        if not keys:
            return
        n = sum(len(results[k]) for k in keys)
        delta = {k: costs[k][against][0]-costs[k][arm][0] for k in keys}
        sign = Counter((costs[k][arm][1] > costs[k][against][1]) -
                       (costs[k][arm][1] < costs[k][against][1]) for k in keys)
        print(group, NAMES[arm], NAMES[against], len(keys), n,
              mb(sum(costs[k][arm][0] for k in keys), n), mb(sum(delta.values()), n),
              sign[1], sign[0], sign[-1], min(delta, key=delta.get), max(delta, key=delta.get), sep="\t")
    for group, keys in [("all", list(results)), ("whole", [k for k in results if not marked[k]])] + [
            (g, [k for k in results if k.partition(":")[0] == g])
            for g in sorted({k.partition(":")[0] for k in results})]:
        for i in range(len(NAMES)):
            score(group, keys, i, 0)
        for i,j in [(5,4), (8,7), (8,5), (9,2), (9,5)]:
            score(group, keys, i, j)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    result, marks, counts = read(Path(sys.argv[1]), Path(sys.argv[2]))
    print("checked", len(result), "passages", dict(counts), file=sys.stderr)
    emit(result, marks)
