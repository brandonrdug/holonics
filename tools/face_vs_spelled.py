#!/usr/bin/env -S python3 -I
"""face_vs_spelled.py DIR [DIR ...]: a ruler (the lead, November 28; the formal thread's and Fable's read of 20:43 UTC before the level
learns from its own face, and the formal thread's split of 21:05 UTC). Whether the level's face holds news past her own spelling of a
held unit where a word opens.

DIR is a `read-face` output: `face.tsv` (a line a compared epoch: row, epoch, its successor's held index or `-`, the face's code of the
successor on 2^(-20) bits, the successor's span [start, end) in the known stream) and `join.tsv` (a line a compared place: row, place,
her own code at its symbol, the joined code or `-`). For each epoch whose successor is a held unit: the face's code of it
(-log2 (1 - p_esc) - log2 p(u)) against her spelled code of the same unit at those places, the sum of her own codes over [start, end).
The join has news only where the first stands under the second (r at the unit's letters is that comparison made letter by letter).
Each held successor is `met` where an earlier compared epoch of its row had the same unit as successor, `new` otherwise.
Prints, in bits a unit: the count, the share of units the face codes under her spelling, both means and their difference, by the unit's
length and by met and new, and the summed news `sum max(0, spelled - face)` a unit. With two DIRs or more read on the same rows, the
first against the second (an arm against its control), paired epoch by epoch: the fall in the face's code `Δf` and the rise in the news
`Δn`, by met and new and over all. Outside the machine; floats at the exterior.
"""
import sys
from collections import defaultdict

UNIT = float(1 << 20)


def read(d):
    her = {}
    for line in open(f'{d}/join.tsv'):
        r, t, h, _ = line.rstrip('\n').split('\t')
        her[(int(r), int(t))] = int(h) / UNIT
    rows = defaultdict(list)
    for line in open(f'{d}/face.tsv'):
        r, j, u, c, start, end = line.rstrip('\n').split('\t')
        rows[int(r)].append((int(j), u, int(c) / UNIT, int(start), int(end)))
    out = {}
    missing = 0
    for r, v in rows.items():
        v.sort()
        seen = set()
        for j, u, c, start, end in v:
            if u == '-':
                continue
            spans = [her.get((r, t)) for t in range(start, end)]
            if any(s is None for s in spans):
                missing += 1
            else:
                out[(r, j)] = (u, c, float(sum(s for s in spans if s is not None)), end - start, u in seen)
            seen.add(u)
    return out, missing


def summary(label, v):
    n = len(v)
    if n == 0:
        return
    under = sum(1 for f, s in v if f < s) / n
    mf, ms = sum(f for f, _ in v) / n, sum(s for _, s in v) / n
    news = sum(max(0.0, s - f) for f, s in v) / n
    print(f"FACE_VS_SPELLED {label} units={n} face_under_spelled={under:.3f} face_bits={mf:.3f} spelled_bits={ms:.3f} "
          f"spelled_less_face={ms - mf:+.3f} news_a_unit={news:.3f}")


def main():
    reads = []
    for d in sys.argv[1:]:
        out, missing = read(d)
        reads.append(out)
        print(f"FACE_VS_SPELLED {d} held_units_read={len(out)} unread={missing}")
        by = defaultdict(list)
        for (u, f, s, length, met) in out.values():
            by[f'length={length}'].append((f, s))
            by['met' if met else 'new'].append((f, s))
            by['all'].append((f, s))
        for k in sorted(by, key=lambda k: (k in ('met', 'new', 'all'), ['met', 'new', 'all'].index(k) if k in ('met', 'new', 'all') else int(k.split('=')[1]))):
            summary(k, by[k])
    if len(reads) >= 2:
        a, b = reads[0], reads[1]
        both = [k for k in a if k in b and a[k][0] == b[k][0]]
        for label, sel in (('met', [k for k in both if a[k][4]]), ('new', [k for k in both if not a[k][4]]), ('all', both)):
            if not sel:
                continue
            n = len(sel)
            df = sum(b[k][1] - a[k][1] for k in sel) / n
            news = lambda x, k: max(0.0, x[k][2] - x[k][1])
            dn = sum(news(a, k) - news(b, k) for k in sel) / n
            print(f"FACE_VS_SPELLED_PAIRED {label} units={n} delta_f_fall={df:+.4f} delta_n_rise={dn:+.4f} ratio={dn / df if df else float('nan'):+.3f}")


if __name__ == '__main__':
    main()
