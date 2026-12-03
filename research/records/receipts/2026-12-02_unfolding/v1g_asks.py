#!/usr/bin/env python3
"""The rules panel's asks read in their own act: the switch and the joined face at an answer's places, beside what she wrote there (guess V1g).

usage: v1g_asks.py PLACES ASKS_WRITTEN

PLACES is the lead's `read-place-shares` output with the panel's asks as rows (the prompt an ask, the reference its answer; PLACE
rows: name, offset in the answer, written class, the joined face's share of the written symbol, her own face's, the switch,
whether the joined face's top is the written symbol, the reader's share, then the reader's share by kind: held, mirror, run,
key, centre, close, head edge, begin, end, slip). ASKS_WRITTEN is the lead's `write-next` output on the same rows at the same
state. Neither is in the tree. Over the asks whose table answer has two places and differs from base ten's, counts and means
only, by the answer's place: where the switch stands (under 0.5, 0.5 to 0.8, 0.8 or more), how often the joined face's top is the
table's symbol in each band, and the same split by whether the symbol she wrote from the bare prompt was the table's. The second
place's row is read with the reference's first place given, and her write's second place follows her own first.
"""
import collections
import sys

NL = "\\n"


def ten_says(e):
    x, op, y = e.split(" ")
    return str(int(x) * int(y) if op == "*" else int(x) + int(y))


places = {}
for line in open(sys.argv[1]):
    f = line.rstrip("\n").split("\t")
    if f[0] == "PLACE":
        places[f[1], int(f[2])] = [float(v) for v in f[4:]]
band = lambda r: "the switch under 0.5" if r < 0.5 else ("the switch 0.5 to 0.8" if r < 0.8 else "the switch 0.8 or more")
acc = collections.defaultdict(lambda: collections.defaultdict(lambda: [0, 0, 0.0, 0.0, 0.0]))
both = collections.Counter()
for line in open(sys.argv[2]):
    name, prompt, hers, ref = line.rstrip("\n").split("\t")
    radix = int(name.split(":")[1].split("-")[0][1:])
    e = prompt.split(NL)[-1][:-3]
    if len(ref) != 2 or ten_says(e) == ref or (name, 1) not in places:
        continue
    held = "radix seven" if radix == 7 else "trained radices"
    ans = hers.split(NL)[0]
    for j in (0, 1):
        joined, own, rho, top, reader = places[name, j][:5]
        key = places[name, j][8]
        wrote = ans[j:j + 1] == ref[j]
        for split in ("every ask", "she wrote the table's" if wrote else "she wrote another"):
            a = acc[held, f"place {j + 1}", split][band(rho)]
            a[0] += 1; a[1] += int(top); a[2] += rho; a[3] += key; a[4] += own
    both[held, "the switch 0.8 or more at both places" if min(places[name, 0][2], places[name, 1][2]) >= 0.8 else "under 0.8 at one or both", "she wrote the table's answer" if ans == ref else "she wrote another"] += 1
for key in sorted(acc):
    n = sum(a[0] for a in acc[key].values())
    print(f"{key[0]}, {key[1]}, {key[2]}: {n} places")
    for b in ("the switch under 0.5", "the switch 0.5 to 0.8", "the switch 0.8 or more"):
        a = acc[key][b]
        if a[0]:
            print(f"    {b:24} {a[0]:4d} places; the joined face's top the table's at {a[1]:4d}; means: the switch {a[2] / a[0]:.3f}, the key's share {a[3] / a[0]:.3f}, her own face's share of the table's symbol {a[4] / a[0]:.3f}")
for key in sorted(both):
    print(key, both[key])
