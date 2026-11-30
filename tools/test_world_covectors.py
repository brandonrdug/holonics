#!/usr/bin/env -S python3 -I
"""Controls for world_covectors.py: planted streams whose shares are known, read back with their spread from the lines the ruler
prints; a family with no standing covector printed as out of reach; a log without a family's products refused."""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import world_covectors  # noqa: E402

GROUPS, STREAMS = 8, world_covectors.STREAMS


def gram_line(label, sums):
    """The ruler's line for a family whose sums are `sums[group * STREAMS + stream]`, each a list of entries."""
    n = len(sums)
    values = [sum(x * y for x, y in zip(sums[a], sums[b])) for a in range(n) for b in range(a, n)]
    return f"WORLD_GRAM family={label} start=0 entries={len(sums[0])} grain=24 products=" + ",".join(f"{v:.6e}" for v in values)


def main():
    passed = 0
    rng = random.Random(20261130)
    n = 3000
    means = [rng.gauss(0.0, 1.0) for _ in range(n)]

    def family(share_s, noise, standing=1.0):
        """Each group's sums: the arithmetic world's standing covector `m` in two equal halves, the sentence world's `−share_s m` and
        the passage's `−(1 − share_s) m`, each entry with its own scatter."""
        sums = []
        for _ in range(GROUPS):
            for scale in (0.5, 0.5, -share_s, -(1.0 - share_s)):
                sums.append([standing * scale * m + rng.gauss(0.0, noise) for m in means])
        return sums

    held = gram_line("7", family(0.25, 2.0))
    still = gram_line("8", family(0.25, 2.0, standing=0.0))
    streams = f"WORLD_STREAMS sections=16 groups={GROUPS} regions:sites:compared arithmetic_1=1000:36000:35000 arithmetic_2=1008:36200:35200 sentences=1300:120000:18000 passage=640:480000:470000"
    code = "WORLD_CODE stream=arithmetic kind=answers places=16000 bits=0.61000 groups=0.60000,0.62000,0.61000,0.59000,0.63000,0.61000,0.60000,0.62000"
    text = "\n".join(["FIELD_COMMAND read-world-covectors", streams, code, "WORLD_CODE massless=2", held, still]) + "\n"
    families, count, met = world_covectors.parse(text)
    assert [f[0] for f in families] == ["7", "8"] and count == GROUPS and met["arithmetic_2"] == (1008, 36200, 35200) and met["sections"] == 16, (count, met)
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
    assert "READ arithmetic a section: regions 125.5 sites 4512.5 compared 4387.5" in rows, rows[-3:]
    # a stream's code with the spread of its eight groups' means (their deviation over the root of eight)
    assert world_covectors.codes(text)[0][:4] == ("arithmetic", "answers", 16000, 0.61) and abs(world_covectors.codes(text)[0][4] - 0.00463) < 0.0001, world_covectors.codes(text)
    assert rows[-1] == "READ code arithmetic answers: 0.6100±0.0046 bits a place over 16000 places", rows[-1]
    passed += 1
    for bad in ("WORLD_GRAM family=3 start=0 entries=2 grain=24 products=1.0,2.0\n", "WORLD_STREAMS sections=8 groups=8\n",
                "\n".join([f"WORLD_STREAMS sections=8 groups=4 regions:sites:compared passage=1:2:3", held]) + "\n"):
        try:
            world_covectors.parse(bad)
        except ValueError:
            passed += 1
        else:
            raise AssertionError(("read", bad[:60]))
    print(f"world_covectors controls: {passed} passed")


if __name__ == "__main__":
    main()
