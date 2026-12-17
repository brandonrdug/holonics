#!/usr/bin/env -S python3 -I
"""The spoken digits laid in a world as rasters, beside the written ones (the December 16 evening plan, works 1 and 2).

`waves ear DIR PARTS` prints each recording as a raster of the ear's levels (0 to 48, quarter places below its loudest moment).
Here a raster becomes a line of the world as a written digit's is, a name, the raster, the name and a line end, its levels on one
scale of 8 (a level times 8 over 49, the kinds 0 to 7), named apart from the written digits ('A' to 'J' for 0 to 9: a name asks for
one sense). The speaker held is shown and never heard. The heard are dealt in the order of a step near 0.618 of their count and
coprime to it, so every speaker and digit is spread over the world. A written digit's ink is laid at the top kind (7), its paper
at 0: one band of 8 kinds holds both senses, and the rings' coarse band (the top half of the kinds) is ink in one and loudness in
the other. An octet of the band's other kinds (1 to 6) standing in the world's text is made '?' (the rung's world holds one, a 2 in
a post about XML).

  sound_raster.py lay EAR HELD WORLD OUT   the world's lines of sound cells (a line of 20 or more of the wave's octets, C0, C1,
                                          F5 to FF) replaced in order by the heard rasters, every written raster's ink moved to 7:
                                          OUT.txt; the held speaker's rasters, OUT-shown.txt
  sound_raster.py ink FILE OUT             a file of written rasters (a name, its pixels at 0 and 1, the name, a line end) with its
                                          ink at 7, for the shown and the judge's rasters
"""
import math
import re
import sys

LEVELS, SCALE, INK = 8, 49, 7
CELLS = re.compile(rb'(?<=\n)[\xc0\xc1\xf5-\xff]{20,}[^\n]*\n')


def written(side):
    return re.compile(rb'(?<=\n)([0-9])([\x00\x01]{%d})\1\n' % (side * side))


def rasters(ear):
    """Each recording's line of the world, and its speaker."""
    lines = open(ear).read().split('\n')
    rows, bands = map(int, lines[0].split())
    for line in lines[1:]:
        if not line.strip():
            continue
        v = list(map(int, line.split()))
        speaker, digit, cells = v[1], v[2], v[3:]
        if len(cells) != rows * bands:
            raise ValueError("a raster of the wrong size")
        name = bytes([ord('A') + digit])
        yield speaker, name + bytes(min(c * LEVELS // SCALE, LEVELS - 1) for c in cells) + name + b'\n', rows * bands


def dealt(rows):
    n = len(rows)
    if n < 2:
        return rows
    step = next(s for s in range(n * 618 // 1000, n) if math.gcd(s, n) == 1)
    return [rows[(k * step) % n] for k in range(n)]


def inked(data, side):
    ink = bytes.maketrans(b'\x01', bytes([INK]))
    return written(side).sub(lambda m: m.group(1) + m.group(2).translate(ink) + m.group(1) + b'\n', data)


def lay(ear, held, world, out):
    heard, shown, size = [], [], 0
    for speaker, row, size in rasters(ear):
        (shown if speaker == held else heard).append(row)
    heard = dealt(heard)
    data = open(world, 'rb').read().translate(bytes.maketrans(bytes(range(2, INK)), b'?' * (INK - 2)))
    side = math.isqrt(size)
    data = inked(data, side) if side * side == size else data
    cells = list(CELLS.finditer(data))
    if len(cells) != len(heard):
        raise ValueError(f"{len(cells)} lines of sound cells in the world for {len(heard)} heard rasters")
    parts, at = [], 0
    for m, row in zip(cells, heard):
        parts += [data[at:m.start()], row]
        at = m.end()
    parts.append(data[at:])
    open(out + '.txt', 'wb').write(b''.join(parts))
    open(out + '-shown.txt', 'wb').write(b''.join(shown))
    print(f"{len(heard)} heard rasters laid in place of the sound cells, {len(shown)} shown; written ink at {INK}")


def main(argv):
    if len(argv) == 5 and argv[0] == 'lay':
        return lay(argv[1], int(argv[2]), argv[3], argv[4])
    if len(argv) == 3 and argv[0] == 'ink':
        data = b'\n' + open(argv[1], 'rb').read()
        side = math.isqrt(data.index(b'\n', 1) - 1 - 2)   # a line: a name, side x side pixels, the name
        open(argv[2], 'wb').write(inked(data, side)[1:])
        return None
    raise SystemExit(__doc__)


if __name__ == '__main__':
    main(sys.argv[1:])
