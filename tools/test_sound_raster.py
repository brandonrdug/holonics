#!/usr/bin/env -S python3 -I
"""Controls of tools/sound_raster.py: the spoken rasters laid in a world in place of its sound cells."""
import os
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sound_raster  # noqa: E402

failed = []


def check(what, ok):
    print(f"sound-raster control {what}: {'ok' if ok else 'FAILED'}")
    if not ok:
        failed.append(what)


with tempfile.TemporaryDirectory() as d:
    ear, world, out = os.path.join(d, 'ear'), os.path.join(d, 'world'), os.path.join(d, 'out')
    # two parts by two bands (a side of 2); speaker 1 heard, speaker 2 held; levels 0, 6, 7 and 48 of 49
    open(ear, 'w').write("2 2\n0 1 0 0 6 7 48\n0 1 1 48 48 0 0\n0 2 2 7 7 7 7\n0 1 3 1 2 3 4\n")
    cells = bytes([0xC0, 0xC1] + [0xF5] * 20)
    text = b'a\n' + cells + b' = zero\nb \x02 c\n5\x00\x01\x01\x005\n' + cells + b' = one\n' + cells + b' = three\nend\n'
    open(world, 'wb').write(text)
    sound_raster.lay(ear, 2, world, out)
    laid = open(out + '.txt', 'rb').read()
    rows = [line for line in laid.split(b'\n') if line[:1] in (b'A', b'B', b'D')]
    check("every heard raster takes a line of cells", len(rows) == 3 and cells not in laid)
    check("a level is a level times 8 over 49, at most 7", b'A\x00\x00\x01\x07A' in laid)
    check("named apart from the written digits", sorted(r[:1] for r in rows) == [b'A', b'B', b'D'])
    check("a written digit's ink is laid at 7", b'\n5\x00\x07\x07\x005\n' in laid)
    check("an octet of the band's kinds in the text is made '?'", b'b ? c' in laid)
    check("the held speaker is shown, never heard", open(out + '-shown.txt', 'rb').read() == b'C\x01\x01\x01\x01C\n')
    open(world, 'wb').write(text + cells + b' = two\n')
    try:
        sound_raster.lay(ear, 2, world, out)
        check("cells without a raster are refused", False)
    except ValueError:
        check("cells without a raster are refused", True)
    shown = os.path.join(d, 'shown')
    open(shown, 'wb').write(b'7\x01\x00\x00\x017\n3\x00\x00\x01\x013\n')
    sys.argv = ['sound_raster.py', 'ink', shown, shown + '7']
    sound_raster.main(sys.argv[1:])
    check("a file of written rasters takes its ink at 7", open(shown + '7', 'rb').read() == b'7\x07\x00\x00\x077\n3\x00\x00\x07\x073\n')

print("sound-raster controls:", "all held" if not failed else f"{len(failed)} failed")
sys.exit(1 if failed else 0)
