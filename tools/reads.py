#!/usr/bin/env python3
"""Reads of a write beside bits: what she wrote, read against the world she heard.

    python3 tools/reads.py --world W.txt --write R.txt [--window 30] [--commonest 63]

An exterior receipt, like tools/copy_length.py: nothing in the machine consumes it, its inputs are two plain files, and it prints
integers. Bits score her on pasts the world made and say nothing of the pasts she makes, so a run's lines carry these beside them:

  windows    distinct windows of `window` bytes in the write, and how many there are. A writer that retraces herself has few.
  words      the write's words (runs of bytes between a space, a `/` or a line end) never seen among the world's, in thousandths of
             the write's words, beside the same share for the world's last stretch of as many words against all before it; and the
             mean word length of each, in hundredths of a byte.
  knows d    what a word knows of the word d later, in millibits: the mutual information of their classes (each of the world's
             `commonest` commonest words a class, every other word one more), for the world's last stretch of as many words as the
             write holds and for the write. Beside each, its floor: the same estimate with each word paired instead with the word a
             golden stride of the whole away (tools/walk.py), which has the same classes in the same shares and no order between
             them. An estimate from N pairs over many classes stands above nought when nothing is known, so a read is real only
             where it stands above its floor.
  again g    of the rarer words (outside the world's thousand commonest) met again, the share met within g words of the last time,
             in thousandths; beside it the same for the words reordered by a golden stride, which keeps them and takes their order
             away. A writer who knows what her passage is about says its rarer words again soon after.
  voice      for the words of each person (I, YOU, HE, SHE, with their cases and their own), the count in each stretch of a hundred
             words, and how much one stretch's count goes with the next's: Pearson's correlation, in thousandths. A voice held across
             stretches carries; a writer whose nearest past is all she holds carries nothing.
  kept r     what a passage keeps: of the words a rarity r says the world said (1-3, 4-15, 16-63, 64-255, 256-1023 or 1024 times
             and more; for the world's last stretch, in what it heard before), in thousandths, those already said in the hundred
             words before; beside each the same with the words reordered by a golden stride, which keeps them and takes their order
             away. A rare word comes as often as its passage has it: in the world's prose it was said in the hundred before nearly a
             third of the time.

Every logarithm is a whole number: log2 to 2^-20 of a place by repeated squaring (`lg`).
"""
import argparse
import sys
from collections import Counter

from walk import stride

FRACTION = 20                     # binary places kept below the point of a logarithm
DISTANCES = (1, 2, 3, 4, 6, 8, 16, 32, 64, 128, 256)
RARER, GAPS, STRETCH = 1000, (100, 1000), 100
RARITIES = ((1, 3), (4, 15), (16, 63), (64, 255), (256, 1023), (1024, None))   # how often the world said a word
PERSONS = {"I": (b"I", b"ME", b"MY", b"MYSELF", b"MINE", b"I'M", b"I'LL", b"I'VE", b"I'D"),
           "YOU": (b"YOU", b"YOUR", b"YOURS", b"YOURSELF", b"YOU'RE", b"YOU'LL"),
           "HE": (b"HE", b"HIM", b"HIS", b"HIMSELF"), "SHE": (b"SHE", b"HER", b"HERS", b"HERSELF")}


def lg(n):
    """⌊log2(n) · 2^FRACTION⌋ for a whole n ≥ 1, by integers: the place of the top bit, then one squaring a fraction place."""
    top = n.bit_length() - 1
    span = 2 * FRACTION + 64
    y, r = (n << span) >> top, top << FRACTION          # y / 2^span in [1, 2)
    for i in range(FRACTION):
        y = (y * y) >> span
        if y >> (span + 1):
            y >>= 1
            r |= 1 << (FRACTION - 1 - i)
    return r


def words(text):
    return text.replace(b"/", b" ").replace(b"\n", b" ").split()


def windows(text, width):
    total = max(len(text) - width + 1, 0)
    return len({text[i:i + width] for i in range(total)}), total


def unheard(written, heard):
    seen = set(heard)
    return sum(w not in seen for w in written) * 1000 // max(len(written), 1)


def knows(classes, d):
    """Millibits that the class of a word tells of the class d words on."""
    return informs(Counter(zip(classes, classes[d:])))


def floor(classes):
    """The same estimate with no order: each word beside the word a golden stride of the whole away."""
    n = len(classes)
    s = stride(n) if n > 1 else 1
    return informs(Counter((classes[i], classes[i * s % n]) for i in range(n)))


def informs(pairs):
    n = sum(pairs.values())
    if not n:
        return 0
    rows, cols = Counter(), Counter()
    for (a, b), c in pairs.items():
        rows[a] += c
        cols[b] += c
    total = sum(c * (lg(c * n) - lg(rows[a] * cols[b])) for (a, b), c in pairs.items())
    return max(total, 0) * 1000 // (n << FRACTION)


def again(written, rarer):
    """Of the rarer words met again, thousandths met within each gap of the last meeting."""
    last, gaps = {}, []
    for i, w in enumerate(written):
        if w in rarer:
            continue
        if w in last:
            gaps.append(i - last[w])
        last[w] = i
    return [sum(g <= k for g in gaps) * 1000 // max(len(gaps), 1) for k in GAPS]


def kept(written, count, span=100):
    """By rarity, thousandths of the words the world said (count) that were said in the `span` words before."""
    hit, met, last = [0] * len(RARITIES), [0] * len(RARITIES), {}
    for i, w in enumerate(written):
        c = count.get(w, 0)
        for r, (lo, hi) in enumerate(RARITIES):
            if c >= lo and (hi is None or c <= hi):
                met[r] += 1
                hit[r] += w in last and i - last[w] <= span
        last[w] = i
    return [h * 1000 // max(m, 1) for h, m in zip(hit, met)]


def doubled(written):
    """Thousandths of the words that are the word before them again."""
    return sum(1 for a, b in zip(written, written[1:]) if a == b) * 1000 // max(len(written), 1)


def reordered(written):
    n = len(written)
    s = stride(n) if n > 1 else 1
    return [written[i * s % n] for i in range(n)]


def root(n):
    """⌊√n⌋ by Newton's step on integers."""
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def carries(counts):
    """Thousandths of Pearson's correlation between each stretch's count and the next's; nought when either does not vary."""
    x, y = counts[:-1], counts[1:]
    n = len(x)
    sxy = n * sum(a * b for a, b in zip(x, y)) - sum(x) * sum(y)
    sxx, syy = n * sum(a * a for a in x) - sum(x) ** 2, n * sum(b * b for b in y) - sum(y) ** 2
    d = root(sxx * syy)
    return 0 if not d else (sxy * 1000 + (d >> 1)) // d if sxy >= 0 else -((-sxy * 1000 + (d >> 1)) // d)


def voice(written):
    up = [w.upper() for w in written]
    rows = [up[k * STRETCH:(k + 1) * STRETCH] for k in range(len(up) // STRETCH)]
    return {p: carries([sum(w in ws for w in r) for r in rows]) if len(rows) > 2 else 0 for p, ws in PERSONS.items()}


def reads(world, write, width=30, commonest=63):
    heard, written = words(world), words(write)
    last = heard[-len(written):] if written else []
    before = heard[:len(heard) - len(written)]
    common = {w: i for i, (w, _) in enumerate(Counter(heard).most_common(commonest))}
    out = {"windows": windows(write, width), "words": len(written),
           "unheard": unheard(written, heard), "world_unheard": unheard(last, before),
           "length": sum(map(len, written)) * 100 // max(len(written), 1),
           "world_length": sum(map(len, last)) * 100 // max(len(last), 1), "knows": []}
    wc = [common.get(w, commonest) for w in written]
    lc = [common.get(w, commonest) for w in last]
    out["floor"] = (floor(lc), floor(wc))
    for d in DISTANCES:
        if d < len(wc):
            out["knows"].append((d, knows(lc, d), knows(wc, d)))
    rarer = {w for w, _ in Counter(heard).most_common(RARER)}
    out["again"] = list(zip(GAPS, again(last, rarer), again(reordered(last), rarer), again(written, rarer),
                            again(reordered(written), rarer)))
    out["voice"] = (voice(last), voice(written))
    out["doubled"] = (doubled(last), doubled(written))
    before_count, heard_count = Counter(before), Counter(heard)
    out["kept"] = list(zip(RARITIES, kept(last, before_count), kept(reordered(last), before_count), kept(written, heard_count),
                           kept(reordered(written), heard_count)))
    return out


def main(argv=None):
    p = argparse.ArgumentParser(description="Reads of a write beside bits.")
    p.add_argument("--world", required=True)
    p.add_argument("--write", required=True)
    p.add_argument("--window", type=int, default=30)
    p.add_argument("--commonest", type=int, default=63)
    a = p.parse_args(argv)
    with open(a.world, "rb") as f:
        world = f.read()
    with open(a.write, "rb") as f:
        write = f.read()
    r = reads(world, write, a.window, a.commonest)
    print(f"windows distinct={r['windows'][0]} of={r['windows'][1]} width={a.window}")
    print(f"words written={r['words']} unheard_permille={r['unheard']} world_unheard_permille={r['world_unheard']} "
          f"length_centi={r['length']} world_length_centi={r['world_length']}")
    print(f"knows floor world_millibits={r['floor'][0]} write_millibits={r['floor'][1]}")
    for d, w, m in r["knows"]:
        print(f"knows d={d} world_millibits={w} write_millibits={m}")
    for g, w, ws, m, ms in r["again"]:
        print(f"again within={g} world_permille={w} world_reordered_permille={ws} write_permille={m} write_reordered_permille={ms}")
    for p in PERSONS:
        print(f"voice {p} world_permille={r['voice'][0][p]} write_permille={r['voice'][1][p]}")
    print(f"doubled world_permille={r['doubled'][0]} write_permille={r['doubled'][1]}")
    for (lo, hi), w, ws, m, ms in r["kept"]:
        print(f"kept said={lo}-{hi if hi else 'more'} world_permille={w} world_reordered_permille={ws} write_permille={m} write_reordered_permille={ms}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
