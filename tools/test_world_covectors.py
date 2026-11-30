#!/usr/bin/env -S python3 -I
"""Controls for world_covectors.py: planted streams whose shares are known, read back with their spread from the lines the ruler
prints, in the first build's four streams and in the seven of the second; a planted scatter read back from four unlike groups; the
held step's fall summed over its streams; a family with no standing covector printed as out of reach; a log without a family's
products, or with a stream in one half alone, refused."""
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import world_covectors  # noqa: E402

GROUPS = 8
SEVEN = ["answers_1", "answers_2", "expressions_1", "expressions_2", "held", "sentences", "passage"]


def gram_line(label, sums):
    """The ruler's line for a family whose sums are `sums[group * streams + stream]`, each a list of entries."""
    n = len(sums)
    values = [sum(x * y for x, y in zip(sums[a], sums[b])) for a in range(n) for b in range(a, n)]
    return f"WORLD_GRAM family={label} start=0 entries={len(sums[0])} grain=24 unopened=0 products=" + ",".join(f"{v:.6e}" for v in values)


def main():
    passed = 0
    rng = random.Random(20261130)
    n = 3000
    means = [rng.gauss(0.0, 1.0) for _ in range(n)]

    def family(scales, noise, standing=1.0):
        """Each group's sums: the standing covector `m` at each stream's scale, each entry with its own scatter."""
        return [[standing * scale * m + rng.gauss(0.0, noise) for m in means] for _ in range(GROUPS) for scale in scales]

    # 1. The first build's log: the arithmetic world whole in two halves, the sentence world's −0.25 m and the passage's −0.75 m.
    four = (0.5, 0.5, -0.25, -0.75)
    held = gram_line("7", family(four, 2.0))
    still = gram_line("8", family(four, 2.0, standing=0.0))
    streams = f"WORLD_STREAMS sections=16 groups={GROUPS} regions:sites:compared arithmetic_1=1000:36000:35000 arithmetic_2=1008:36200:35200 sentences=1300:120000:18000 passage=640:480000:470000"
    code = "WORLD_CODE stream=arithmetic kind=answers places=16000 bits=0.61000 groups=0.60000,0.62000,0.61000,0.59000,0.63000,0.61000,0.60000,0.62000"
    text = "\n".join(["FIELD_COMMAND read-world-covectors", streams, code, "WORLD_CODE massless=2", held, still]) + "\n"
    families, count, met, layout = world_covectors.parse(text)
    assert [f[0] for f in families] == ["7", "8"] and count == GROUPS and met["arithmetic_2"] == (1008, 36200, 35200) and met["sections"] == 16, (count, met)
    assert layout.names == world_covectors.FIRST_BUILD and layout.a == (0, 1) and layout.held is None, layout.names
    passed += 1
    # the planted shares, 0.25 and 0.75, back within three of their own spreads, the spreads small against the shares
    whole, spread, reached = world_covectors.read(families[0][2], count)
    assert reached and abs(whole["sentences"] - 0.25) < 3 * spread["sentences"] and abs(whole["passage"] - 0.75) < 3 * spread["passage"], (whole, spread)
    assert spread["sentences"] < 0.05 and spread["passage"] < 0.05 and abs(whole["closes"] - 1.0) < 3 * spread["closes"], spread
    assert abs(whole["plant"] - 1.0) < 3 * spread["plant"] and 0.0 < whole["stands"] < 0.5, (whole, spread)
    passed += 1
    # scatter alone: nothing stands, and the family is out of reach
    whole, spread, reached = world_covectors.read(families[1][2], count)
    assert not reached, (whole, spread)
    passed += 1
    rows = world_covectors.table(text, {"7": "level:enc"}).splitlines()
    assert rows[0].split("\t") == ["family", "name", "entries", "of_all", "stands", "plant", "passage", "sentences", "closes", "p.s"], rows[0]
    assert rows[1].split("\t")[:3] == ["7", "level:enc", "3000"] and "±" in rows[1].split("\t")[7] and rows[2].split("\t")[6:9] == ["-", "-", "-"], rows[1:3]
    assert rows[3].split("\t")[0] == "all" and rows[4].startswith("READ whole material, 8 groups: passage +0.7"), rows[3:5]
    assert rows[5].startswith("COST\tfall\town\tby arithmetic\tby sentences\tby passage\tdescent\tspread\tdrift\theat\tscatter") and rows[6].startswith("COST arithmetic\t-\t"), rows[5:7]
    assert "READ arithmetic a section: regions 125.5 sites 4512.5 compared 4387.5" in rows, rows[-3:]
    # a stream's code with the spread of its eight groups' means (their deviation over the root of eight)
    first = world_covectors.codes(text)[0]
    assert first[:4] == ("arithmetic", "answers", 16000, 0.61) and abs(first[4] - 0.00463) < 0.0001 and first[5] is None, first
    assert rows[-1] == "READ code arithmetic answers: 0.6100±0.0046 bits a place over 16000 places", rows[-1]
    passed += 1

    # 2. The second build's log: the answers and the expressions in two halves each (0.1 m and 0.4 m a half), the held records'
    # answers at 0.5 m, the sentence world's −0.25 m and the passage's −0.75 m, every sum with a scatter of 2 an entry.
    seven = (0.1, 0.1, 0.4, 0.4, 0.5, -0.25, -0.75)
    sums = family(seven, 2.0)
    streams = f"WORLD_STREAMS sections=16 groups={GROUPS} regions:sites:compared " + " ".join(f"{name}={100 + i}:3600:{900 + i}" for i, name in enumerate(SEVEN))
    steps = [f"WORLD_STEP stream={name} fall={1.0 + i:.6e} groups=" + ",".join(f"{1.0 + i + 0.1 * (g - 3.5):.6e}" for g in range(GROUPS)) for i, name in enumerate(SEVEN)]
    kinds = ["WORLD_CODE stream=held kind=sum places=800 bits=0.25000 records=200 whole=0.5100 first=0.6300 groups=" + ",".join(["0.25000"] * GROUPS)]
    text = "\n".join(["WORLD_PARTS regions=62 entries=3000 differing=3 whole_power=4.000000e6 difference_power=1.000000e0", streams, *kinds, *steps,
                      "WORLD_POWER read=9.500000e5 second=1.000000e6 unopened=12 first_rate=3", gram_line("7", sums)]) + "\n"
    families, count, met, layout = world_covectors.parse(text)
    assert layout.names == SEVEN and layout.a1 == (0, 2) and layout.a2 == (1, 3) and layout.held == 4 and (layout.sentences, layout.passage) == (5, 6), layout.names
    assert [name for name, _, _ in layout.costs()] == ["arithmetic", "answers", "expressions", "held"], layout.costs()
    assert met["parts"] == (1.0, 4.0e6, 3) and met["power"] == (9.5e5, 1.0e6, 12, 3) and len(met["steps"]) == 7, met
    passed += 1
    # the arithmetic world is its four halves: the shares and the plant as planted
    m = families[0][2]
    whole, spread, reached = world_covectors.read(m, count, layout)
    assert reached and abs(whole["sentences"] - 0.25) < 3 * spread["sentences"] and abs(whole["passage"] - 0.75) < 3 * spread["passage"], (whole, spread)
    assert abs(whole["plant"] - 1.0) < 3 * spread["plant"], (whole, spread)
    passed += 1
    # a cost's pushes in bits a section: the held records' own push 0.25 |m|², the arithmetic world's push on them 0.5 |m|², the
    # passage's −0.375 |m|², over 2^32 and the square of a group's two sections
    groups = list(range(count))
    c = world_covectors.cost(m, layout, groups, (layout.held,), None, 2)
    unit = sum(x * x for x in means) / (world_covectors.GRAINS_A_BIT * 4)
    assert abs(c["own"] / unit - 0.25) < 0.05 and abs((c["by answers"] + c["by expressions"]) / unit - 0.5) < 0.05 and abs(c["by passage"] / unit + 0.375) < 0.05, {k: v / unit for k, v in c.items()}
    assert abs(c["descent"] / unit - (0.5 - 0.125 - 0.375)) < 0.08, c["descent"] / unit
    passed += 1
    # the planted scatter: tr(C_X C_k) of the groups' sums is entries · var_X · var_k, the arithmetic world four sums of variance 4
    got = world_covectors.scatter(m, layout.count, layout.a, (layout.passage,), groups)
    assert 0.7 < got / (n * 16.0 * 4.0) < 1.4, got / (n * 16.0 * 4.0)
    got = world_covectors.scatter(m, layout.count, layout.a, layout.a, groups)
    assert 0.7 < got / (n * 16.0 * 16.0) < 1.4, got / (n * 16.0 * 16.0)
    heat = math.log(2) / (2 * world_covectors.GRAINS_A_BIT ** 2 * 4)
    c = world_covectors.cost(m, layout, groups, layout.a, (layout.a1, layout.a2), 2)
    assert abs(c["scatter by passage"] / (heat * world_covectors.scatter(m, layout.count, layout.a, (layout.passage,), groups)) - 1.0) < 1e-9, c
    assert abs(c["scatter"] - sum(c["scatter by " + k] for k in layout.deposited)) < 1e-12 * abs(c["scatter"]) and abs(c["plant"] - 1.0) < 0.4, c
    passed += 1
    # the held step's fall: a cost's streams summed group by group, the spread the groups' deviation over the root of eight
    mean, spread = world_covectors.fall(met["steps"], ["answers_1", "answers_2", "expressions_1", "expressions_2"])
    assert abs(mean - 10.0) < 1e-9 and abs(spread - 0.4 * math.sqrt(sum((g - 3.5) ** 2 for g in range(GROUPS)) / 7 / 8)) < 1e-9, (mean, spread)
    assert all(math.isnan(x) for x in world_covectors.fall({}, ["held"])), world_covectors.fall({}, ["held"])
    passed += 1
    rows = world_covectors.table(text).splitlines()
    cost = [r for r in rows if r.startswith("COST")]
    assert cost[0].split("\t")[:7] == ["COST", "fall", "own", "by answers", "by expressions", "by sentences", "by passage"], cost[0]
    assert [r.split("\t")[0] for r in cost[1:]] == ["COST arithmetic", "COST answers", "COST expressions", "COST held"], cost
    assert cost[1].split("\t")[1].startswith("+10±") and cost[4].split("\t")[1].startswith("+5±") and cost[4].split("\t")[-1] == "-", (cost[1], cost[4])
    # the spread, the drift and the heat from the push and the held step's fall at the first moment's rate: descent = D + F,
    # fall = D − F/15, so the arithmetic world's row (fall 10) holds spread = 15 (descent − 10) / 16 and spread + drift = descent
    head, row = cost[0].split("\t"), cost[1].split("\t")
    at = {key: float(row[head.index(key)].split("±")[0]) for key in ("fall", "descent", "spread", "drift", "heat")}
    # (the planted streams cancel, so the descent reads zero and the row is the held step's alone; three printed digits)
    assert abs(at["spread"] - 15 * (at["descent"] - at["fall"]) / 16) < 0.05 and abs(at["spread"] + at["drift"] - at["descent"]) < 0.05, at
    assert abs(at["drift"] - at["heat"] - at["fall"]) < 0.05, at
    spread, drift, heat = world_covectors.rest(816.5, 128.8, 1 / 8)
    assert abs(spread - 644.7) < 0.1 and abs(drift - 171.8) < 0.1 and abs(heat - 42.98) < 0.01 and abs(drift - heat - 128.8) < 1e-9, (spread, drift, heat)
    passed += 1
    assert any(r.startswith("READ step: the held step lowers the deposited streams' cost by +23±") for r in rows), [r for r in rows if "step" in r]
    assert "READ power: the read's own summed covector holds 0.950 of the state's second moment over its opened entries (12 entries unopened)" in rows, rows
    assert "READ parts: a half read whole less its two parts holds 2.50e-07 of the whole's power (3 entries differ)" in rows, rows
    assert "READ answers a section: regions 12.6 sites 450.0 compared 112.6" in rows and "READ held a section: regions 6.5 sites 225.0 compared 56.5" in rows, rows
    assert rows[-1] == "READ code held sum: 0.2500±0.0000 bits a place over 800 places, 200 records, whole 0.510, first 0.630", rows[-1]
    passed += 1
    # an answer's code by the count of records before it in its region: read where the log holds it, one line a stream
    deep = text + "WORLD_DEPTH stream=held before=1 records=90 whole=0.9120 first=0.9800\nWORLD_DEPTH stream=held before=0 records=110 whole=0.9990 first=1.0000\nWORLD_DEPTH stream=answers before=0 records=400 whole=0.9700 first=0.9900\n"
    assert world_covectors.depths(text) == {} and world_covectors.depths(deep)["held"] == [(1, 90, 0.912, 0.98), (0, 110, 0.999, 1.0)], world_covectors.depths(deep)
    rows = world_covectors.table(deep).splitlines()
    assert rows[-2:] == ["READ depth held, whole (first) by records before: 0: 0.999 (1.000) of 110, 1: 0.912 (0.980) of 90",
                         "READ depth answers, whole (first) by records before: 0: 0.970 (0.990) of 400"], rows[-2:]
    assert world_covectors.parse(deep)[1:3] == world_covectors.parse(text)[1:3], "the depth lines leave the rest of the read as it was"
    passed += 1

    for bad in ("WORLD_GRAM family=3 start=0 entries=2 grain=24 products=1.0,2.0\n", "WORLD_STREAMS sections=8 groups=8\n",
                "\n".join(["WORLD_STREAMS sections=8 groups=4 regions:sites:compared passage=1:2:3", held]) + "\n",
                "\n".join(["WORLD_STREAMS sections=8 groups=8 regions:sites:compared answers_1=1:2:3 sentences=1:2:3 passage=1:2:3", held]) + "\n"):
        try:
            world_covectors.parse(bad)
        except ValueError:
            passed += 1
        else:
            raise AssertionError(("read", bad[:60]))
    print(f"world_covectors controls: {passed} passed")


if __name__ == "__main__":
    main()
