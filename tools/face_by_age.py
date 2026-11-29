#!/usr/bin/env -S python3 -I
"""face_by_age.py DIR [SKIN]: a ruler (the lead, November 29; the formal thread's G-Z84 of November 28 21:03 UTC). Whether the level's face
holds news past her own spelling at units she met long ago in the passage, beyond the reach of her skins.

DIR is a `read-face` output on long passages (`face.tsv` with each compared epoch's successor span, `join.tsv` with her own code at every
compared place; `tools/face_vs_spelled.py` reads the same files). Each held successor is classed by when its row last had it as a
successor: `new` (never before in the row), `near` (last met at most SKIN places earlier, by the successors' first places; SKIN 1,040,
her longest skin), `far` (more than SKIN places earlier). Prints, by class, the count, the share of units the face codes under her
spelling, both means, the news a unit `sum max(0, spelled - face)`, and the far class's share under her over the new class's.
Outside the machine; floats at the exterior.
"""
import sys
from collections import defaultdict

UNIT = float(1 << 20)


def main():
    d = sys.argv[1]
    skin = int(sys.argv[2]) if len(sys.argv) > 2 else 1040
    her = {}
    for line in open(f'{d}/join.tsv'):
        r, t, h, _ = line.rstrip('\n').split('\t')
        her[(int(r), int(t))] = int(h) / UNIT
    rows = defaultdict(list)
    for line in open(f'{d}/face.tsv'):
        r, j, u, c, start, end = line.rstrip('\n').split('\t')
        rows[int(r)].append((int(j), u, int(c) / UNIT, int(start), int(end)))
    by = defaultdict(list)
    for r, v in rows.items():
        v.sort()
        last = {}
        for j, u, c, start, end in v:
            if u == '-':
                continue
            spans = [her.get((r, t)) for t in range(start, end)]
            if all(s is not None for s in spans):
                s = float(sum(x for x in spans if x is not None))
                k = 'new' if u not in last else ('near' if start - last[u] <= skin else 'far')
                by[k].append((c, s))
                by['all'].append((c, s))
            last[u] = start
    print(f"FACE_BY_AGE {d} skin={skin}")
    share = {}
    for k in ('new', 'near', 'far', 'all'):
        v = by.get(k, [])
        if not v:
            continue
        n = len(v)
        share[k] = sum(1 for f, s in v if f < s) / n
        print(f"FACE_BY_AGE class={k} units={n} face_under_spelled={share[k]:.3f} face_bits={sum(f for f, _ in v) / n:.3f} "
              f"spelled_bits={sum(s for _, s in v) / n:.3f} news_a_unit={sum(max(0.0, s - f) for f, s in v) / n:.3f}")
    if 'far' in share and share.get('new'):
        print(f"FACE_BY_AGE far_over_new={share['far'] / share['new']:.2f}")


if __name__ == '__main__':
    main()
