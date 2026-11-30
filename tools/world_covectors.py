#!/usr/bin/env -S python3 -I
"""world_covectors.py LOG [FAMILIES]: the tables of `athena ... read-world-covectors` (the run-time thread, November 30): at one saved
state, which stream moves which stream's cost, by its push and by its scatter. A host instrument: it reads a log's lines and prints
tables. No law, no state.

The read sums each stream's covector in GROUPS groups of sections and prints each family's products of every sum with every other
(`WORLD_GRAM`) in the metric of the deposit's step, `Σ_i X_i Y_i 2^(−rate_i) / √(v_i + 1)`: what stream Y's push moves stream X's
own cost by in a section, in one unit for every family, on 2^(−32) bits. The streams are named on the `WORLD_STREAMS` line, in the
order of a sum's index: the arithmetic world's answers' places in two halves and its other places (its expressions) in two halves,
the held records' answers (records no section writes: read, never deposited), the sentence world, the passage. A log of the first
build names the arithmetic world whole in two halves (`arithmetic_1`, `arithmetic_2`) and is read as it was.

A product of two streams is read from the pairs of unlike groups alone, `C(X, Y) = Σ_{g ≠ h} ⟨X_g, Y_h⟩ / (G (G − 1))`, so the
scatter of a finite count of sections, independent between groups, leaves its mean.

1. One line a family and one for the whole material, the arithmetic world `a` as the terrain writes it (every half of it):

    of_all     the family's share of the arithmetic world's standing power, C_f(a, a) / C_all(a, a)
    stands     C(a, a) over a group's own power ⟨a_g, a_g⟩: the share of a group's power that stands from group to group
    plant      C(a1, a2) / √(C(a1, a1) C(a2, a2)): the two halves are one stream, so this reads one wherever the read reaches a
               standing covector
    passage    −C(a, p) / C(a, a), the passage's share of the push against the arithmetic world's own
    sentences  −C(a, s) / C(a, a), the sentence world's
    closes     their sum
    p·s        C(p, s) / √(C(p, p) C(s, s))

2. `COST` lines, the whole material, one a cost: the arithmetic world, its answers, its expressions, the held records' answers.
   Bits a section (a product over 2^32 and over the square of a group's sections):

    fall       the fall of X's cost along the step the state holds, Σ_i X̄_i 2^(−rate_i) m_i / (⌊√v_i⌋ + 1) (`WORLD_STEP`): what
               her first moment does carry. Its sum over the deposited streams is the `external` of the state's own section
               lines, the planted law of the read's scale.
    own        C(X, X): what the stream's own standing covector would take off its cost were the first moment equal to it
    by k       C(X, k) for each deposited stream k (answers, expressions, sentences, passage; a first build's log: arithmetic)
    descent    their sum: the frozen state's push on X, the standing spread's power F and a drift D beside it
    spread     F = (2 − a)(descent − fall) / 2, a = 2^(−first_rate) the share of a section's covector her first moment takes
               (`WORLD_POWER`): the part of the push that is the state's draw of its standing spread about rest
    drift      D = (a · descent + (2 − a) · fall) / 2: the part her step is aligned with, a stream still travelling
    heat       (a / (2 − a)) F: what the line pays a section for carrying that spread, a fifteenth of it at a = 1/8
    scatter    (ln 2 / 2) Σ_k tr(C_X P C_k P): the spread read a second way, from the streams' scatter, where X's scatter is its
               curvature (her shares calibrated at X's places: the generated worlds). Read from four unlike groups:
               q = ⟨X_g − X_g′, k_h − k_h′⟩, E[q²] = 4 n² tr(C_X P C_k P) for groups of n sections.
    scatter by k   each stream's part of it
    plant      the cost's own two halves against each other, where it has two

   The deposit carries its step, so at rest the step held before a section prices at minus the heat and a frozen state's push
   stands (2 − a) / a times over the heat (atlas `deposition.stream-descent-heat`; Lean `HNN/StreamHeat`). `spread`, `drift`
   and `heat` suppose sections drawn anew (a generated world's are; a passage's content carries over a few sections) and are
   printed where the log holds the step and the rate. The held records are no part of a deposit: their `fall` is what her step
   carries over to records never written, their `own` what a deposit on them would ask for, their `scatter` what the deposited
   streams' scatter costs them.

Each reading is followed by its spread, from the reads that leave one group out (a jackknife). A family whose standing power
C(a, a) is not over REACH (2) of its own spread is outside the read's reach at this count of sections: its shares print `-`.

`READ` lines give the whole material's shares, the split's planted law (`WORLD_PARTS`: the power of a half read whole less its two
parts, over the whole's), each stream's regions, sites and compared places a section, and each stream's code in bits a place with
its spread over the groups (`WORLD_CODE`); where its places are answers, its records, `whole` (the mean over records of
2^(−the answer's bits): the share a draw at the face's own temperature writes whole) and `first` (the same at the answer's first
place), by kind for the seen and the held records, and by the count of records before the answer in its region (`WORLD_DEPTH`: an
answer's code by the depth of its chain, the last count that many or more). FAMILIES, where given, is a `families.tsv` of `read-widths` (family, name, ...)
for the names.
"""
import itertools
import math
import sys

REACH = 2.0
GRAINS_A_BIT = 2.0 ** 32
FIRST_BUILD = ["arithmetic_1", "arithmetic_2", "sentences", "passage"]


class Layout:
    """The streams of a log, by name: a stream's index in a group's sums, and the index sets the tables read."""

    def __init__(self, names):
        self.names = list(names)
        self.count = len(self.names)
        at = {name: i for i, name in enumerate(self.names)}
        self.halves = {}
        for name, i in at.items():
            stem, _, half = name.rpartition("_")
            if half in ("1", "2") and stem:
                self.halves.setdefault(stem, [None, None])[int(half) - 1] = i
        if any(None in pair for pair in self.halves.values()):
            raise ValueError("a stream in one half alone")
        self.sentences = at.get("sentences")
        self.passage = at.get("passage")
        self.held = at.get("held")
        if self.sentences is None or self.passage is None or not self.halves:
            raise ValueError("streams without the arithmetic world's halves, the sentence world or the passage")
        self.a1 = tuple(pair[0] for pair in self.halves.values())
        self.a2 = tuple(pair[1] for pair in self.halves.values())
        self.a = self.a1 + self.a2
        # the deposited streams by name, each a tuple of sums' indices
        self.deposited = {stem: tuple(pair) for stem, pair in self.halves.items()}
        self.deposited["sentences"] = (self.sentences,)
        self.deposited["passage"] = (self.passage,)

    def costs(self):
        """The costs of the second table: (name, its streams, its two halves or None)."""
        out = []
        if len(self.halves) > 1:
            out.append(("arithmetic", self.a, (self.a1, self.a2)))
        for stem, pair in self.halves.items():
            out.append((stem, tuple(pair), ((pair[0],), (pair[1],))))
        if self.held is not None:
            out.append(("held", (self.held,), None))
        return out


def parse(text):
    """A log's families as (label, entries, products), the count of groups, the streams' counts and the layout. `products` is the
    symmetric matrix of the sums' products, a sum's index `group · streams + stream`."""
    families, streams, groups, names, parts, steps, power = [], None, None, None, None, {}, None
    for line in text.splitlines():
        words = line.split()
        if not words or words[0] == "WORLD_CODE":
            continue
        if words[0] == "WORLD_STREAMS":
            streams, names = {}, []
            for word in words[1:]:
                name, _, value = word.partition("=")
                if name in ("sections", "groups"):
                    streams[name] = int(value)
                elif value.count(":") == 2:
                    streams[name] = tuple(int(x) for x in value.split(":"))
                    names.append(name)
            groups = streams.get("groups")
        elif words[0] == "WORLD_STEP":
            head = dict(w.partition("=")[::2] for w in words[1:])
            steps[head["stream"]] = [float(x) for x in head["groups"].split(",")]
        elif words[0] == "WORLD_POWER":
            head = dict(w.partition("=")[::2] for w in words[1:])
            power = (float(head["read"]), float(head["second"]), int(head["unopened"]), int(head["first_rate"]) if "first_rate" in head else None)
        elif words[0] == "WORLD_PARTS":
            head = dict(w.partition("=")[::2] for w in words[1:])
            parts = (float(head["difference_power"]), float(head["whole_power"]), int(head["differing"]))
        elif words[0] == "WORLD_GRAM":
            head = dict(w.partition("=")[::2] for w in words[1:])
            values = [float(x) for x in head["products"].split(",")]
            n = int((math.isqrt(8 * len(values) + 1) - 1) // 2)
            if n * (n + 1) // 2 != len(values):
                raise ValueError(f"family {head['family']}: {len(values)} products are no triangle")
            matrix = [[0.0] * n for _ in range(n)]
            at = 0
            for a in range(n):
                for b in range(a, n):
                    matrix[a][b] = matrix[b][a] = values[at]
                    at += 1
            families.append((head["family"], int(head["entries"]), matrix))
    if not families:
        raise ValueError("a log without a family's products (WORLD_GRAM)")
    layout = Layout(names if names else FIRST_BUILD)
    extra = {key: value for key, value in (("parts", parts), ("steps", steps), ("power", power)) if value}
    if extra:
        streams = dict(streams or {}, **extra)
    sizes = {len(m) for _, _, m in families}
    if len(sizes) != 1 or sizes.copy().pop() % layout.count != 0 or (groups is not None and sizes != {groups * layout.count}):
        raise ValueError("families whose products are of unlike counts of groups or streams")
    return families, sizes.pop() // layout.count, streams, layout


def codes(text):
    """Each stream's and kind's code: (stream, kind, places, bits a place, its spread over the groups' means, answers), `answers`
    the line's records, whole and first where its places are answers, else None."""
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
        answers = (int(head["records"]), float(head["whole"]), float(head["first"])) if "records" in head else None
        out.append((head["stream"], head["kind"], int(head["places"]), float(head["bits"]), spread, answers))
    return out


def depths(text):
    """Each stream of answers by the count of records before the answer in its region (`WORLD_DEPTH`): {stream: [(before, records,
    whole, first)]}, the last count that many or more."""
    out = {}
    for line in text.splitlines():
        words = line.split()
        if words and words[0] == "WORLD_DEPTH":
            head = dict(w.partition("=")[::2] for w in words[1:])
            out.setdefault(head["stream"], []).append((int(head["before"]), int(head["records"]), float(head["whole"]), float(head["first"])))
    return out


def inner(m, n, g, h, x, y):
    """The product of group g's sum of the streams x with group h's sum of the streams y."""
    return sum(m[g * n + a][h * n + b] for a in x for b in y)


def cross(m, n, x, y, groups):
    """C(X, Y) over the groups given: the mean over ordered pairs of unlike groups of the products of X's sums with Y's, a stream
    a tuple of the streams it adds."""
    total = sum(inner(m, n, g, h, x, y) for g in groups for h in groups if g != h)
    return total / (len(groups) * (len(groups) - 1))


def own(m, n, x, groups):
    """A group's own power of stream X, its mean over the groups."""
    return sum(inner(m, n, g, g, x, x) for g in groups) / len(groups)


def scatter(m, n, x, y, groups):
    """tr(C_X P C_Y P) for the groups' sums: a quarter of the mean of q² over four unlike groups, q = ⟨X_g − X_g′, Y_h − Y_h′⟩."""
    total, count = 0.0, 0
    table = {(g, h): inner(m, n, g, h, x, y) for g in groups for h in groups}
    for g, g2 in itertools.combinations(groups, 2):
        for h, h2 in itertools.combinations(groups, 2):
            if len({g, g2, h, h2}) < 4:
                continue
            q = table[g, h] - table[g, h2] - table[g2, h] + table[g2, h2]
            total += q * q
            count += 1
    return total / (4 * count) if count else float("nan")


def ratio(top, u, v):
    return top / math.sqrt(u * v) if u > 0 and v > 0 else float("nan")


def readings(m, layout, groups):
    n, a = layout.count, layout.a
    s, p = (layout.sentences,), (layout.passage,)
    aa = cross(m, n, a, a, groups)
    power = own(m, n, a, groups)
    return {
        "aa": aa,
        "stands": aa / power if power > 0 else float("nan"),
        "plant": ratio(cross(m, n, layout.a1, layout.a2, groups), cross(m, n, layout.a1, layout.a1, groups), cross(m, n, layout.a2, layout.a2, groups)),
        "passage": -cross(m, n, a, p, groups) / aa if aa != 0 else float("nan"),
        "sentences": -cross(m, n, a, s, groups) / aa if aa != 0 else float("nan"),
        "p.s": ratio(cross(m, n, p, s, groups), cross(m, n, p, p, groups), cross(m, n, s, s, groups)),
    }


def cost(m, layout, groups, x, halves, sections):
    """A cost's second-table readings in bits a section, `sections` a group's count of sections."""
    n = layout.count
    push = GRAINS_A_BIT * sections * sections
    heat = math.log(2) / (2 * GRAINS_A_BIT * GRAINS_A_BIT * sections * sections)
    out = {"own": cross(m, n, x, x, groups) / push}
    for name, k in layout.deposited.items():
        out["by " + name] = cross(m, n, x, k, groups) / push
        out["scatter by " + name] = heat * scatter(m, n, x, k, groups)
    out["descent"] = sum(out["by " + name] for name in layout.deposited)
    out["scatter"] = sum(out["scatter by " + name] for name in layout.deposited)
    if halves:
        out["plant"] = ratio(cross(m, n, halves[0], halves[1], groups), cross(m, n, halves[0], halves[0], groups), cross(m, n, halves[1], halves[1], groups))
    return out


def rest(descent, step, a):
    """The spread's power, the drift and the heat a section from a frozen state's push on a cost and its held step's fall, `a` the
    share of a section's covector the first moment takes: descent = D + F, step = D − (a / (2 − a)) F."""
    spread = (2 - a) * (descent - step) / 2
    return spread, (a * descent + (2 - a) * step) / 2, a / (2 - a) * spread


def fall(steps, names):
    """The fall of a cost along the step the state holds (`WORLD_STEP`), its streams' falls summed group by group: the mean over
    the groups and its spread (their deviation over the root of their count). NaN where the log holds no such line."""
    if not steps or any(name not in steps for name in names):
        return float("nan"), float("nan")
    by = [sum(values) for values in zip(*(steps[name] for name in names))]
    mean = sum(by) / len(by)
    return mean, math.sqrt(sum((v - mean) ** 2 for v in by) / (len(by) - 1) / len(by)) if len(by) > 1 else float("nan")


def jackknife(reading, count):
    """A reading over every group and its spread from the reads that leave one group out."""
    groups = list(range(count))
    whole = reading(groups)
    left = [reading([h for h in groups if h != g]) for g in groups]
    spread = {}
    for key in whole:
        values = [r[key] for r in left]
        if any(math.isnan(v) for v in values):
            spread[key] = float("nan")
        else:
            mean = sum(values) / count
            spread[key] = math.sqrt((count - 1) / count * sum((v - mean) ** 2 for v in values))
    return whole, spread


def read(m, count, layout=None):
    """Each first-table reading with its spread, and whether the standing power is in reach."""
    layout = layout or Layout(FIRST_BUILD)

    def reading(groups):
        r = readings(m, layout, groups)
        r["closes"] = r["passage"] + r["sentences"]
        return r

    whole, spread = jackknife(reading, count)
    reached = whole["aa"] > 0 and not math.isnan(spread["aa"]) and whole["aa"] > REACH * spread["aa"]
    return whole, spread, reached


def cell(x, digits=3):
    return "-" if x is None or math.isnan(x) else f"{x:+.{digits}f}"


def pair(whole, spread, key, shown):
    return f"{cell(whole[key])}±{cell(spread[key])[1:]}" if shown and not math.isnan(whole[key]) else "-"


def bits(whole, spread, key):
    """A reading in bits a section with its spread, three significant digits."""
    if key not in whole or math.isnan(whole[key]):
        return "-"
    return f"{whole[key]:+.3g}±{abs(spread[key]):.2g}" if not math.isnan(spread[key]) else f"{whole[key]:+.3g}"


def table(text, names=None):
    families, count, streams, layout = parse(text)
    names = names or {}
    size = count * layout.count
    total = [[sum(m[a][b] for _, _, m in families) for b in range(size)] for a in range(size)]
    all_whole, _, _ = read(total, count, layout)
    lines = ["family\tname\tentries\tof_all\tstands\tplant\tpassage\tsentences\tcloses\tp.s"]
    for label, entries, m in families + [("all", sum(e for _, e, _ in families), total)]:
        whole, spread, reached = read(m, count, layout)
        of_all = whole["aa"] / all_whole["aa"] if all_whole["aa"] > 0 else float("nan")
        lines.append("\t".join([label, names.get(label, ""), str(entries), cell(of_all), cell(whole["stands"]), pair(whole, spread, "plant", True),
                                pair(whole, spread, "passage", reached), pair(whole, spread, "sentences", reached), pair(whole, spread, "closes", reached),
                                pair(whole, spread, "p.s", True)]))
    whole, spread, reached = read(total, count, layout)
    lines.append(f"READ whole material, {count} groups: passage {pair(whole, spread, 'passage', reached)} sentences {pair(whole, spread, 'sentences', reached)} "
                 f"closes {pair(whole, spread, 'closes', reached)} plant {pair(whole, spread, 'plant', True)} stands {cell(whole['stands'])}")
    sections = streams.get("sections") if streams else None
    if sections:
        per = sections // count
        keys = (["fall", "own"] + ["by " + k for k in layout.deposited] + ["descent", "spread", "drift", "heat", "scatter"]
                + ["scatter by " + k for k in layout.deposited] + ["plant"])
        lines.append("COST\t" + "\t".join(keys) + "\t(bits a section; plant is a ratio)")
        steps = streams.get("steps") or {}
        rate = (streams.get("power") or (None,) * 4)[3]
        for name, x, halves in layout.costs():
            c, s = jackknife(lambda groups, x=x, halves=halves: cost(total, layout, groups, x, halves, per), count)
            c["fall"], s["fall"] = fall(steps, [layout.names[i] for i in x])
            if rate is not None and not math.isnan(c["fall"]):
                a = 2.0 ** -rate
                c["spread"], c["drift"], c["heat"] = rest(c["descent"], c["fall"], a)
                s["spread"] = (2 - a) / 2 * math.hypot(s["descent"], s["fall"])
                s["drift"] = math.hypot(a * s["descent"], (2 - a) * s["fall"]) / 2
                s["heat"] = a / (2 - a) * s["spread"]
            lines.append("COST " + name + "\t" + "\t".join(bits(c, s, key) for key in keys))
        if steps:
            every = [layout.names[i] for k in layout.deposited.values() for i in k]
            lines.append(f"READ step: the held step lowers the deposited streams' cost by {bits(*[{'x': v} for v in fall(steps, every)], 'x')} bits a section (the section lines' external, its sign turned)")
    if streams and "power" in streams:
        mine, second, unopened = streams["power"][:3]
        lines.append(f"READ power: the read's own summed covector holds {mine / second if second > 0 else float('nan'):.3f} of the state's second moment over its opened entries ({unopened} entries unopened)")
    if streams and "parts" in streams:
        difference, whole_power, differing = streams["parts"]
        lines.append(f"READ parts: a half read whole less its two parts holds {difference / whole_power if whole_power > 0 else float('nan'):.2e} of the whole's power ({differing} entries differ)")
    if sections:
        rows = {name: [streams.get(layout.names[i]) for i in k] for name, k in layout.deposited.items()}
        if layout.held is not None:
            rows["held"] = [streams.get("held")]
        for name, parts in rows.items():
            if all(parts):
                regions, sites, compared = (sum(p[k] for p in parts) for k in range(3))
                lines.append(f"READ {name} a section: regions {regions / sections:.1f} sites {sites / sections:.1f} compared {compared / sections:.1f}")
    for stream, kind, places, code, spread, answers in codes(text):
        tail = f", {answers[0]} records, whole {answers[1]:.3f}, first {answers[2]:.3f}" if answers else ""
        lines.append(f"READ code {stream} {kind}: {code:.4f}±{cell(spread, 4)[1:]} bits a place over {places} places{tail}")
    for stream, rows in depths(text).items():
        lines.append(f"READ depth {stream}, whole (first) by records before: " + ", ".join(f"{before}: {whole:.3f} ({first:.3f}) of {records}" for before, records, whole, first in sorted(rows)))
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
