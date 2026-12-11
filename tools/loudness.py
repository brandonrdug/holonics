#!/usr/bin/env python3
"""Reads of a sound she wrote beside the world's: loudness over time, and whether there is a voice in it.

    python3 tools/loudness.py --world W.pcm --write R.wav [--rate 16000] [--frame 320]

An exterior receipt, like tools/reads.py: nothing in the machine consumes it, its inputs are two files of 16-bit little-endian
samples (a file ending in .wav has its 44 octets of header skipped), and it prints integers. Bits a sample score her on pasts the
world made; whether her sound has silences and syllables is read here, a frame of `frame` samples at a time, for the write and
for the world: all of the world for `loud` and `silent` (she writes from all she heard, and one speaker's minute is 8 dB from
another's), and its last stretch of as many frames as the write holds for the rest:

  loud       the loudness of the middle frame, of the quiet tenth and of the loud tenth, in tenths of a decibel below full scale
             (ten times the logarithm of the frame's mean square over the square of the largest sample).
  silent     the frames more than 30 decibels below the loud tenth, in thousandths of the frames.
  rises      how often loudness crosses its middle going up, in a hundred seconds. Syllables come three or four a second.
  knows d    what a frame's loudness knows of the loudness d frames later, in millibits: the mutual information of their levels
             (eight, by rank), less the estimate's rise from its occupied cells.
  rough      how rough the wave is: the mean step between neighbouring samples over the mean sample, in hundredths. Speech is
             near 35; noise is above 100.
  pitched    of the frames that are not silent, those whose wave matches itself, 2.5 to 16 ms later, by more than half (the
             match the correlation of the frame with itself that much later, over the root of both energies), in thousandths.
             A voice has a pitch in most of its frames; loudness alone says nothing of it.
  tube       what the shape of a frame's wave (its first reflection, how far a sample goes with the one before, in sixteenths)
             knows of the next frame's, in millibits. A mouth moves slowly, so a voice's shape carries; a fixed shape knows nought.
  slow       the energy the wave carries as the mean of each 256 samples, in thousandths of all its energy. A voice has next
             to none below its pitch (a few thousandths); a pulse that only goes one way leaves the tube a mean to carry, and
             on December 11 two thirds of a write lay there, under everything else in it.

A loudness that reads like speech is not a voice: on December 11 a write of steady noise shaped only in loudness read well on
the first four lines and was noise to the ear. The lines after them are for that.

Every logarithm is a whole number: log2 to 2^-20 of a place by repeated squaring (tools/reads.py, `lg`).
"""
import argparse
import array
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from reads import FRACTION, lg  # noqa: E402

LEVELS = 8
FULL = 1 << 15                    # the largest sample
DECIBEL = (30103, 10000)          # ten times log10(2), as a ratio: decibels a binary place of a mean square
LAGS = (1, 2, 5, 10, 25, 50)
SLOW = 256                        # the samples whose mean is read as the wave's slow part: 16 ms at 16 kHz


def samples(path):
    with open(path, "rb") as f:
        raw = f.read()
    if path.endswith(".wav"):
        raw = raw[44:]
    a = array.array("h")
    a.frombytes(raw[:len(raw) - len(raw) % 2])
    if sys.byteorder == "big":
        a.byteswap()
    return a


def frames(a, frame):
    """Each whole frame's sum of squares."""
    return [sum(x * x for x in a[i:i + frame]) for i in range(0, len(a) - frame + 1, frame)]


def below_full(energy, frame):
    """A frame's loudness in tenths of a decibel below full scale; an empty frame lies as far below as one unit of energy."""
    return (lg(FULL * FULL * frame) - lg(energy if energy else 1)) * DECIBEL[0] * 10 // DECIBEL[1] >> FRACTION


def knows(levels, d):
    """What a level knows of the level d later, in millibits, less the estimate's rise from its occupied cells."""
    pairs = len(levels) - d
    if pairs <= 0:
        return 0
    joint, row, col = {}, [0] * LEVELS, [0] * LEVELS
    for a, b in zip(levels, levels[d:]):
        joint[a, b] = joint.get((a, b), 0) + 1
        row[a] += 1
        col[b] += 1
    total = sum(c * (lg(c) + lg(pairs)) - c * (lg(row[a]) + lg(col[b])) for (a, b), c in joint.items())
    rise = len(joint) - sum(1 for r in row if r) - sum(1 for c in col if c) + 1
    millibits = (total * 1000 // pairs) >> FRACTION
    return millibits - rise * 1000 * 7213 // (pairs * 10000)  # 1 / (2 ln 2) is 0.7213


def voice(a, frame, below, loud):
    """How rough the wave is; of the frames not silent, the share with a pitch; and what a frame's shape knows of the next's."""
    n = len(below)
    steps = sum(abs(a[i] - a[i - 1]) for i in range(1, len(a)))
    size = sum(abs(x) for x in a)
    live = [i for i in range(1, n) if below[i] <= loud + 300]
    pitched, shape = 0, [0] * n
    for i in range(n):
        f = a[i * frame:(i + 1) * frame]
        with_last = sum(f[t] * f[t - 1] for t in range(1, frame))
        energy = sum(x * x for x in f)
        shape[i] = (with_last * 8 // energy + 8) if energy else 8  # the first reflection, in sixteenths from -8 to 8
    for i in live:
        now = a[i * frame:(i + 1) * frame]
        e_now = sum(x * x for x in now)
        for lag in range(40, 257, 4):
            start = i * frame - lag
            if start < 0:
                break
            was = a[start:start + frame]
            met = sum(x * y for x, y in zip(now, was))
            if met > 0 and 4 * met * met > e_now * sum(x * x for x in was):  # the match is more than a half
                pitched += 1
                break
    pairs = [(shape[i], shape[i + 1]) for i in live if i + 1 < n]
    joint, row, col = {}, {}, {}
    for x, y in pairs:
        joint[x, y] = joint.get((x, y), 0) + 1
        row[x] = row.get(x, 0) + 1
        col[y] = col.get(y, 0) + 1
    knows_next = 0
    if pairs:
        total = sum(c * (lg(c) + lg(len(pairs))) - c * (lg(row[x]) + lg(col[y])) for (x, y), c in joint.items())
        knows_next = ((total * 1000 // len(pairs)) >> FRACTION) - (len(joint) - len(row) - len(col) + 1) * 1000 * 7213 // (len(pairs) * 10000)
    whole = sum(x * x for x in a)
    slow = sum(sum(a[i:i + SLOW]) ** 2 for i in range(0, len(a) - SLOW + 1, SLOW))
    return {"rough": steps * 100 // size if size else 0, "pitched": pitched * 1000 // len(live) if live else 0, "tube": knows_next,
            "slow": slow * 1000 // (SLOW * whole) if whole else 0}


def levels(a, frame):
    """The loudness of the middle frame, of the quiet tenth and of the loud tenth, and the silent frames in a thousand."""
    below = sorted((below_full(e, frame) for e in frames(a, frame)), reverse=True)  # the quietest first
    n = len(below)
    loud = below[n - 1 - n // 10]
    return {"middle": below[n // 2], "quiet": below[n // 10], "loud": loud, "silent": sum(1 for b in below if b > loud + 300) * 1000 // n if n else 0}


def read(a, frame, rate):
    energy = frames(a, frame)
    n = len(energy)
    order = sorted(range(n), key=lambda i: (energy[i], i))
    below = [below_full(e, frame) for e in energy]
    by_loudness = sorted(below, reverse=True)  # the quietest first
    middle, quiet, loud = by_loudness[n // 2], by_loudness[n // 10], by_loudness[n - 1 - n // 10]
    level = [0] * n
    for rank, i in enumerate(order):
        level[i] = rank * LEVELS // n
    rises = sum(1 for i in range(1, n) if below[i] <= middle < below[i - 1])
    return {
        **voice(a, frame, below, loud),
        "frames": n, "middle": middle, "quiet": quiet, "loud": loud,
        "silent": sum(1 for b in below if b > loud + 300) * 1000 // n if n else 0,
        "rises": rises * 100 * rate // (n * frame) if n else 0,
        "knows": [knows(level, d) for d in LAGS],
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--world", required=True)
    ap.add_argument("--write", required=True)
    ap.add_argument("--rate", type=int, default=16000)
    ap.add_argument("--frame", type=int, default=320)
    args = ap.parse_args()
    write = samples(args.write)
    whole = samples(args.world)
    world = whole[max(0, len(whole) - len(write) // args.frame * args.frame):]
    w, r = read(world, args.frame, args.rate), read(write, args.frame, args.rate)
    w.update(levels(whole, args.frame))
    print("loud frames=%d world_middle=%d world_quiet_tenth=%d world_loud_tenth=%d write_middle=%d write_quiet_tenth=%d write_loud_tenth=%d"
          % (r["frames"], w["middle"], w["quiet"], w["loud"], r["middle"], r["quiet"], r["loud"]))
    print("silent world_permille=%d write_permille=%d" % (w["silent"], r["silent"]))
    print("rises world_in_100_seconds=%d write_in_100_seconds=%d" % (w["rises"], r["rises"]))
    for d, a, b in zip(LAGS, w["knows"], r["knows"]):
        print("knows d=%d world_millibits=%d write_millibits=%d" % (d, a, b))
    print("rough world_hundredths=%d write_hundredths=%d" % (w["rough"], r["rough"]))
    print("pitched world_permille=%d write_permille=%d" % (w["pitched"], r["pitched"]))
    print("tube world_millibits=%d write_millibits=%d" % (w["tube"], r["tube"]))
    print("slow world_permille=%d write_permille=%d" % (w["slow"], r["slow"]))


if __name__ == "__main__":
    main()
