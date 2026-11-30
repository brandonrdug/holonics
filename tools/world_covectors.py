#!/usr/bin/env -S python3 -I
"""world_covectors.py LOG [FAMILIES]: the table of `athena ... read-world-covectors` (the run-time thread, November 30): at one saved
state, which stream holds the arithmetic world's covector off its own zero. A host instrument: it reads a log's lines and prints a
table. No law, no state.

The read sums each stream's covector in GROUPS groups of sections (the arithmetic world `a`, in its two halves; the sentence world
`s`; the passage `p`) and prints each family's products of every sum with every other (`WORLD_GRAM`) in the metric of the
deposit's step, `Σ_i X_i Y_i 2^(−rate_i) / √(v_i + 1)`: what stream Y's push moves stream X's own cost by in a section, in one unit
for every family. A product of two streams is read here from the pairs of unlike groups alone,
`C(X, Y) = Σ_{g ≠ h} ⟨X_g, Y_h⟩ / (G (G − 1))`, so the scatter of a finite count of sections, independent between groups, leaves its
mean. The arithmetic world's own push lowers its cost by C(a, a) a section and another stream's raises it by −C(a, k), so of the
push against it

    the passage's share       σ_p = −C(a, p) / C(a, a)
    the sentence world's      σ_s = −C(a, s) / C(a, a)

and their sum (the column `closes`) is one where the entries rest (the streams' covectors cancel entry by entry), over one while
the arithmetic world's law is losing ground, and under one while it is regained.

One line a family and one for the whole material:

    of_all    the family's share of the arithmetic world's standing power, C_f(a, a) / C_all(a, a)
    stands    C(a, a) over a group's own power ⟨a_g, a_g⟩: the share of a group's power that stands from group to group
    plant     C(a1, a2) / √(C(a1, a1) C(a2, a2)): the arithmetic world's two halves are one stream, so this reads one wherever
              the read reaches a standing covector
    p·s       C(p, s) / √(C(p, p) C(s, s)): the passage's and the sentence world's standing covectors against each other

Each share is followed by its spread, from the reads that leave one group out (a jackknife). A family whose standing power
C(a, a) is not over REACH (2) of its own spread is outside the read's reach at this count of sections: its shares print `-`.

`READ` lines give the whole material's shares, each stream's regions, sites and compared places a section, and each stream's code
in bits a place with its spread over the groups (`WORLD_CODE`: the arithmetic world's answers apart from its expressions, the
sentence world's answers, the passage's places). FAMILIES, where given, is a `families.tsv` of `read-widths` (family, name, ...)
for the names.
"""
import math
import sys

REACH = 2.0
STREAMS = 4
A1, A2, S, P = range(STREAMS)


def parse(text):
    """A log's families as (label, entries, products), the count of groups and the streams' counts. `products` is the symmetric
    matrix of the sums' products, a sum's index `group · STREAMS + stream`."""
    families, streams, groups = [], None, None
    for line in text.splitlines():
        words = line.split()
        if not words or words[0] == "WORLD_CODE":
            continue
        if words[0] == "WORLD_STREAMS":
            streams = {}
            for word in words[1:]:
                name, _, value = word.partition("=")
                if name in ("sections", "groups"):
                    streams[name] = int(value)
                elif value.count(":") == 2:
                    streams[name] = tuple(int(x) for x in value.split(":"))
            groups = streams.get("groups")
        elif words[0] == "WORLD_GRAM":
            head = dict(w.partition("=")[::2] for w in words[1:])
            values = [float(x) for x in head["products"].split(",")]
            n = int((math.isqrt(8 * len(values) + 1) - 1) // 2)
            if n * (n + 1) // 2 != len(values) or n % STREAMS != 0:
                raise ValueError(f"family {head['family']}: {len(values)} products are no triangle of groups of {STREAMS} sums")
            matrix = [[0.0] * n for _ in range(n)]
            at = 0
            for a in range(n):
                for b in range(a, n):
                    matrix[a][b] = matrix[b][a] = values[at]
                    at += 1
            families.append((head["family"], int(head["entries"]), matrix))
    if not families:
        raise ValueError("a log without a family's products (WORLD_GRAM)")
    sizes = {len(m) for _, _, m in families}
    if len(sizes) != 1 or (groups is not None and sizes != {groups * STREAMS}):
        raise ValueError("families whose products are of unlike counts of groups")
    return families, sizes.pop() // STREAMS, streams


def codes(text):
    """Each stream's and kind's code: (stream, kind, places, bits a place, its spread over the groups' means)."""
    out = []
    for line in text.splitlines():
        words = line.split()
        if not words or words[0] != "WORLD_CODE":
            continue
        head = dict(w.partition("=")[::2] for w in words[1:])
        if "stream" not in head:
            continue
        means = [float(x) for x in head["groups"].split(",") if x != "-"]
        mean = sum(means) / len(means)
        spread = math.sqrt(sum((x - mean) ** 2 for x in means) / (len(means) - 1) / len(means)) if len(means) > 1 else float("nan")
        out.append((head["stream"], head["kind"], int(head["places"]), float(head["bits"]), spread))
    return out


def cross(m, x, y, groups):
    """C(X, Y) over the groups given: the mean over ordered pairs of unlike groups of the products of X's sums with Y's, a stream
    a tuple of the streams it adds (the arithmetic world is its two halves)."""
    total = 0.0
    for g in groups:
        for h in groups:
            if g != h:
                total += sum(m[g * STREAMS + a][h * STREAMS + b] for a in x for b in y)
    return total / (len(groups) * (len(groups) - 1))


def own(m, x, groups):
    """A group's own power of stream X, its mean over the groups."""
    return sum(m[g * STREAMS + a][g * STREAMS + b] for g in groups for a in x for b in x) / len(groups)


def readings(m, groups):
    a = (A1, A2)
    aa = cross(m, a, a, groups)
    ratio = lambda top, u, v: top / math.sqrt(u * v) if u > 0 and v > 0 else float("nan")  # noqa: E731
    return {
        "aa": aa,
        "stands": aa / own(m, a, groups) if own(m, a, groups) > 0 else float("nan"),
        "plant": ratio(cross(m, (A1,), (A2,), groups), cross(m, (A1,), (A1,), groups), cross(m, (A2,), (A2,), groups)),
        "passage": -cross(m, a, (P,), groups) / aa if aa != 0 else float("nan"),
        "sentences": -cross(m, a, (S,), groups) / aa if aa != 0 else float("nan"),
        "p.s": ratio(cross(m, (P,), (S,), groups), cross(m, (P,), (P,), groups), cross(m, (S,), (S,), groups)),
    }


def read(m, count):
    """Each reading with its spread from the reads that leave one group out, and whether the standing power is in reach."""
    groups = list(range(count))
    whole = readings(m, groups)
    whole["closes"] = whole["passage"] + whole["sentences"]
    left = []
    for g in groups:
        r = readings(m, [h for h in groups if h != g])
        r["closes"] = r["passage"] + r["sentences"]
        left.append(r)
    spread = {}
    for key in whole:
        values = [r[key] for r in left]
        if any(math.isnan(v) for v in values):
            spread[key] = float("nan")
        else:
            mean = sum(values) / count
            spread[key] = math.sqrt((count - 1) / count * sum((v - mean) ** 2 for v in values))
    reached = whole["aa"] > 0 and not math.isnan(spread["aa"]) and whole["aa"] > REACH * spread["aa"]
    return whole, spread, reached


def cell(x, digits=3):
    return "-" if x is None or math.isnan(x) else f"{x:+.{digits}f}"


def pair(whole, spread, key, shown):
    return f"{cell(whole[key])}±{cell(spread[key])[1:]}" if shown and not math.isnan(whole[key]) else "-"


def table(text, names=None):
    families, count, streams = parse(text)
    names = names or {}
    size = count * STREAMS
    total = [[sum(m[a][b] for _, _, m in families) for b in range(size)] for a in range(size)]
    all_whole, _, _ = read(total, count)
    lines = ["family\tname\tentries\tof_all\tstands\tplant\tpassage\tsentences\tcloses\tp.s"]
    for label, entries, m in families + [("all", sum(e for _, e, _ in families), total)]:
        whole, spread, reached = read(m, count)
        of_all = whole["aa"] / all_whole["aa"] if all_whole["aa"] > 0 else float("nan")
        lines.append("\t".join([label, names.get(label, ""), str(entries), cell(of_all), cell(whole["stands"]), pair(whole, spread, "plant", True),
                                pair(whole, spread, "passage", reached), pair(whole, spread, "sentences", reached), pair(whole, spread, "closes", reached),
                                pair(whole, spread, "p.s", True)]))
    whole, spread, reached = read(total, count)
    lines.append(f"READ whole material, {count} groups: passage {pair(whole, spread, 'passage', reached)} sentences {pair(whole, spread, 'sentences', reached)} "
                 f"closes {pair(whole, spread, 'closes', reached)} plant {pair(whole, spread, 'plant', True)} stands {cell(whole['stands'])}")
    if streams and streams.get("sections"):
        n = streams["sections"]
        rows = {"arithmetic": [streams.get("arithmetic_1"), streams.get("arithmetic_2")], "sentences": [streams.get("sentences")], "passage": [streams.get("passage")]}
        for name, parts in rows.items():
            if all(parts):
                regions, sites, compared = (sum(p[k] for p in parts) for k in range(3))
                lines.append(f"READ {name} a section: regions {regions / n:.1f} sites {sites / n:.1f} compared {compared / n:.1f}")
    for stream, kind, places, bits, spread in codes(text):
        lines.append(f"READ code {stream} {kind}: {bits:.4f}±{cell(spread, 4)[1:]} bits a place over {places} places")
    return "\n".join(lines) + "\n"


def main(argv):
    if len(argv) not in (2, 3):
        sys.exit(__doc__)
    names = {}
    if len(argv) == 3:
        for line in open(argv[2], encoding="utf-8").read().splitlines()[1:]:
            cells = line.split("\t")
            if len(cells) > 1:
                names[cells[0]] = cells[1]
    sys.stdout.write(table(open(argv[1], encoding="utf-8").read(), names))


if __name__ == "__main__":
    main(sys.argv)
