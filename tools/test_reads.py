"""Tests of tools/reads.py, the reads of a write beside bits.

    python3 -m unittest tools/test_reads.py

Every input is synthetic: a write that repeats one sentence, one that walks evenly through its words, and the logarithm at powers of
two and between them.
"""
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import reads as rd  # noqa: E402


def de_bruijn(k, n):
    """The de Bruijn sequence of order n over k symbols, by concatenating Lyndon words (Fredricksen, Kessler and Maiorana)."""
    a, seq = [0] * (k * n), []

    def db(t, p):
        if t > n:
            if n % p == 0:
                seq.extend(a[1:p + 1])
            return
        a[t] = a[t - p]
        db(t + 1, p)
        for j in range(a[t - p] + 1, k):
            a[t] = j
            db(t + 1, t)
    db(1, 1)
    return seq


class Log(unittest.TestCase):
    def test_powers_of_two_are_exact(self):
        for k in range(0, 70, 7):
            self.assertEqual(rd.lg(1 << k), k << rd.FRACTION)

    def test_between_powers_is_monotone_and_close(self):
        # log2 3 = 1.5849625007..., and 1.5849625007 · 2^20 = 1661953.6...: the floor is kept
        self.assertEqual(rd.lg(3), 1661953)
        last = 0
        for n in range(1, 2000):
            self.assertGreaterEqual(rd.lg(n), last)
            last = rd.lg(n)


class Reads(unittest.TestCase):
    def test_a_writer_that_repeats_has_few_windows_and_knows_far(self):
        world = b"the cat sat on the mat " * 20 + b" ".join(b"w%d" % (i % 50) for i in range(5000))
        write = b"the cat sat on the mat " * 200
        r = rd.reads(world, write, width=10)
        self.assertLessEqual(r["windows"][0], 23)
        self.assertEqual(r["unheard"], 0)
        far = dict((d, m) for d, _, m in r["knows"])
        self.assertGreater(far[256], 1000)        # a period of six words informs its word 256 on as much as its neighbour

    def test_words_whose_pairs_are_even_know_nothing(self):
        # a de Bruijn sequence over four words holds every run of six once, so at distances up to five every pair is as common
        # as every other, and a word knows nothing of the word d on
        seq = de_bruijn(4, 6)
        world = b" ".join(b"w%d" % i for i in seq * 3)
        r = rd.reads(world, world[-len(world) // 3:], commonest=4)
        for d, _world, m in r["knows"]:
            if d <= 5:
                self.assertEqual((d, m), (d, 0))
        self.assertLess(r["floor"][1], 10)

    def test_unheard_share_counts_words_not_in_the_world(self):
        r = rd.reads(b"a b c d", b"a b x y", width=3)
        self.assertEqual(r["unheard"], 500)
        self.assertEqual(r["words"], 4)


class AgainAndVoice(unittest.TestCase):
    def test_a_rarer_word_said_every_fifty_words_comes_back_within_a_hundred(self):
        common = [b"c%d" % (i % 7) for i in range(2000)]
        write = [b"zebra" if i % 50 == 0 else common[i] for i in range(2000)]
        self.assertEqual(rd.again(write, set(common)), [1000, 1000])
        gone = rd.again([b"r%d" % (i % 600) for i in range(3000)], set())
        self.assertEqual(gone, [0, 1000])            # every rarer word met again 600 words on: past a hundred, within a thousand

    def test_a_voice_held_for_ten_stretches_carries_and_one_that_alternates_carries_against(self):
        held = [b"she" if (i // 1000) % 2 and i % 10 == 0 else b"the" for i in range(20000)]
        flip = [b"i" if (i // 100) % 2 and i % 10 == 0 else b"the" for i in range(20000)]
        self.assertGreater(rd.voice(held)["SHE"], 800)
        self.assertEqual(rd.voice(flip)["I"], -1000)
        self.assertEqual(rd.voice(flip)["HE"], 0)    # a count that never varies carries nothing

    def test_a_passage_keeps_its_rare_word_and_a_reordering_loses_it(self):
        # a rare word said four times in a passage of sixty common words, the passage forty times over different rare words:
        # met again within the hundred before three times in four; reordered across the whole, almost never
        write, count = [], {}
        for p in range(40):
            words = [b"c%d" % (i % 9) for i in range(60)]
            for k in (5, 20, 35, 50):
                words[k] = b"rare%d" % p
            write += words
        for w in write:
            count[w] = count.get(w, 0) + 1
        k = rd.kept(write, count)
        self.assertEqual(k[1], 750)                  # each rare word said four times: the last three were said in the hundred before
        common = next(r for r, (lo, hi) in enumerate(rd.RARITIES) if count[b"c0"] >= lo and (hi is None or count[b"c0"] <= hi))
        self.assertGreaterEqual(k[common], 990)      # the common words, every one but each's first within nine
        self.assertLess(rd.kept(rd.reordered(write), count)[1], 100)

    def test_a_word_said_twice_running_is_doubled_once(self):
        self.assertEqual(rd.doubled(["the", "the", "cat", "sat", "sat", "sat"]), 3 * 1000 // 6)
        self.assertEqual(rd.doubled(["a", "b", "a", "b"]), 0)

    def test_root_is_the_floor(self):
        for n in range(0, 5000):
            r = rd.root(n)
            self.assertTrue(r * r <= n < (r + 1) * (r + 1), n)


if __name__ == "__main__":
    unittest.main()
