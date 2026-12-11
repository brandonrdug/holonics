"""Tests of tools/loudness.py, the reads of a sound's loudness over time.

    python3 -m unittest tools/test_loudness.py

Every input is synthetic: a square wave at full scale, the same wave on for ten frames and off for ten, and a wave whose
loudness steps through a de Bruijn sequence of its levels, so that the next two frames are as often each level.
"""
import array
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import loudness as ld  # noqa: E402
from test_reads import de_bruijn  # noqa: E402

FRAME, RATE = 320, 16000


def square(frames, top):
    return array.array("h", [top if i % 2 else -top for i in range(frames * FRAME)])


class Loudness(unittest.TestCase):
    def test_full_scale_is_nought_below(self):
        self.assertEqual(ld.below_full(ld.FULL * ld.FULL * FRAME, FRAME), 0)

    def test_half_the_amplitude_is_six_decibels_below(self):
        e = ld.frames(square(1, ld.FULL // 2), FRAME)[0]
        self.assertEqual(ld.below_full(e, FRAME), 60)

    def test_a_steady_wave_has_no_silence_and_no_rises(self):
        r = ld.read(square(200, 8000), FRAME, RATE)
        self.assertEqual((r["silent"], r["rises"], r["middle"], r["quiet"], r["loud"]), (0, 0, r["middle"], r["middle"], r["middle"]))

    def test_a_gated_wave_is_half_silent_and_rises_once_a_gate(self):
        a = array.array("h")
        for _ in range(20):
            a.extend(square(10, 8000))
            a.extend(array.array("h", [0] * (10 * FRAME)))
        r = ld.read(a, FRAME, RATE)
        self.assertEqual(r["frames"], 400)
        self.assertEqual(r["silent"], 500)
        self.assertEqual(r["rises"], 19 * 100 * RATE // (400 * FRAME))
        self.assertGreater(r["knows"][0], 500)   # the next frame is nearly always as loud as this one
        self.assertGreater(r["knows"][3], 900)   # ten frames on, it is always the other

    def test_a_square_wave_is_rough_pitched_and_of_one_shape(self):
        r = ld.read(square(60, 8000), FRAME, RATE)   # every sample the last one turned over: it matches itself two later
        self.assertEqual((r["rough"], r["pitched"], r["tube"]), (199, 1000, 0))

    def test_levels_are_read_over_all_of_a_world(self):
        loud, quiet = square(20, 8000), square(40, 2000)          # a loud third, and two thirds 12 decibels under it
        both = ld.levels(loud + quiet, FRAME)
        self.assertEqual(both["middle"], ld.levels(quiet, FRAME)["middle"])   # the middle frame of all is a quiet one
        self.assertEqual(both["loud"], ld.levels(loud, FRAME)["loud"])        # and the loud tenth a loud one
        self.assertEqual(both["silent"], 0)

    def test_a_mean_is_slow_and_a_wave_about_nought_is_not(self):
        self.assertEqual(ld.read(square(60, 8000), FRAME, RATE)["slow"], 0)          # up and back every two samples: no mean
        lifted = array.array("h", [x // 2 + 4000 for x in square(60, 8000)])           # the same wave riding on a mean as large
        self.assertEqual(ld.read(lifted, FRAME, RATE)["slow"], 500)
        self.assertEqual(ld.read(array.array("h", [5000] * (60 * FRAME)), FRAME, RATE)["slow"], 1000)

    def test_a_wave_that_never_meets_itself_has_no_pitch(self):
        a, v = array.array("h"), 1
        for i in range(60 * FRAME):                  # a shift register's run: no lag within a frame brings it back
            v = (v >> 1) ^ (0xB400 if v & 1 else 0)
            a.append(6000 if v & 1 else -6000)
        r = ld.read(a, FRAME, RATE)
        self.assertLess(r["pitched"], 50)
        self.assertGreater(r["rough"], 80)

    def test_loudness_with_no_order_knows_nothing(self):
        seq = de_bruijn(8, 3) * 8                # every three levels in a row once a pass: the next and the one after are even
        a = array.array("h")
        for level in seq:
            a.extend(square(1, 1000 + 3000 * level))
        r = ld.read(a, FRAME, RATE)
        self.assertEqual(r["frames"], 4096)
        self.assertLess(abs(r["knows"][0]), 20)
        self.assertLess(abs(r["knows"][1]), 20)


if __name__ == "__main__":
    unittest.main()
