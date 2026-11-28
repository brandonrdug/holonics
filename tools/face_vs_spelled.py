#!/usr/bin/env -S python3 -I
"""face_vs_spelled.py DIR [DIR ...]: a ruler (the lead, November 28; the formal thread's and Fable's read of 20:43 UTC before the level
learns from its own face). Whether the level's face holds news past her own spelling of a held unit where a word opens.

DIR is a `read-face` output: `face.tsv` (a line a compared epoch: row, epoch, its successor's held index or `-`, the face's code of the
successor on 2^(-20) bits, the successor's span [start, end) in the known stream) and `join.tsv` (a line a compared place: row, place,
her own code at its symbol, the joined code or `-`). For each epoch whose successor is a held unit: the face's code of it
(-log2 (1 - p_esc) - log2 p(u)) against her spelled code of the same unit at those places, the sum of her own codes over [start, end).
The join has news only where the first stands under the second (r at the unit's letters is that comparison made letter by letter).
Prints, in bits a unit: the count, the share of units the face codes under her spelling, both means and their difference, by the unit's
length, and the summed news `sum max(0, spelled - face)` over the held units a unit. Outside the machine; floats at the exterior.
"""
import sys
from collections import defaultdict

UNIT = float(1 << 20)


def main():
    for d in sys.argv[1:]:
        her = {}
        for line in open(f'{d}/join.tsv'):
            r, t, h, _ = line.rstrip('\n').split('\t')
            her[(int(r), int(t))] = int(h) / UNIT
        by = defaultdict(list)
        missing = 0
        for line in open(f'{d}/face.tsv'):
            r, j, u, c, start, end = line.rstrip('\n').split('\t')
            if u == '-':
                continue
            r, start, end = int(r), int(start), int(end)
            spans = [her.get((r, t)) for t in range(start, end)]
            if any(s is None for s in spans):
                missing += 1
                continue
            f, s = int(c) / UNIT, sum(spans)
            by[end - start].append((f, s))
            by['all'].append((f, s))
        print(f"FACE_VS_SPELLED {d} held_units_read={len(by['all'])} unread={missing}")
        for k in sorted(by, key=lambda k: (k == 'all', k if k != 'all' else 0)):
            v = by[k]
            n = len(v)
            under = sum(1 for f, s in v if f < s) / n
            mf, ms = sum(f for f, _ in v) / n, sum(s for _, s in v) / n
            news = sum(max(0.0, s - f) for f, s in v) / n
            print(f"FACE_VS_SPELLED length={k} units={n} face_under_spelled={under:.3f} face_bits={mf:.3f} spelled_bits={ms:.3f} "
                  f"spelled_less_face={ms - mf:+.3f} news_a_unit={news:.3f}")


if __name__ == '__main__':
    main()
