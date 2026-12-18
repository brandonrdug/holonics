"""Tests of tools/logic_panel.py, the panel of fixed conventions and its ruler.

    python3 -m unittest tools/test_logic_panel.py

The panel's rows are checked against the arithmetic they ask, and the ruler against writes made by hand.
"""
import os
import sys
import tempfile
from pathlib import Path
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import logic_panel as lp  # noqa: E402


class Panel(unittest.TestCase):
    def test_binary_stream_has_no_spare_octet_and_crosses_files(self):
        with tempfile.TemporaryDirectory() as d:
            a, b = Path(d, "first"), Path(d, "second")
            a.write_bytes(bytes(range(256)) + b"first")
            b.write_bytes(b"second")
            self.assertEqual(lp.copied([b"stse", b"rst", b"second", b"\xfff", b""], [a, b]), [4,3,6,2,0])

    def test_octets_disambiguate_literal_backslashes_from_rasters(self):
        rows = [("world:0", "a", "\\0\\1", "abcdef")]
        log = ["gauge octets=world:0 5c305c310207\n"]
        with tempfile.NamedTemporaryFile() as f:
            result = lp.gauge(rows, log, f.name)
            self.assertIn("pixels=2",result[0])
            self.assertIn("of 4 tokens",result[0])

    def test_every_sum_and_product_is_right(self):
        for label, prompt, reference in lp.rows():
            kind = label.split(":")[0]
            if kind in ("sum1", "sum2", "carry", "product"):
                a, op, b = prompt.split()[:3]
                self.assertEqual(int(reference), int(a) + int(b) if op == "+" else int(a) * int(b), label)
            if kind == "sum2":
                self.assertTrue(int(a) % 10 + int(b) % 10 < 10, label)
            if kind == "carry":
                self.assertTrue(int(a) % 10 + int(b) % 10 >= 10, label)

    def test_a_run_of_marks_is_four_marks_with_only_spaces_between(self):
        self.assertTrue(lp.marks_run("not sure . . . ."))
        self.assertTrue(lp.marks_run("so!!!!"))
        self.assertFalse(lp.marks_run("print(f(x)))"))
        self.assertFalse(lp.marks_run("a, b, c, d."))
        self.assertFalse(lp.marks_run("I ' m not sure"))

    def test_orders_hold_no_count_prompt(self):
        school = lp.orders(2)
        prompts = [prompt for label, prompt, _ in lp.rows() if label.split(":")[0] == "count" and not prompt[:1].isdigit()]
        self.assertEqual(len(prompts), 2)
        self.assertTrue(all(prompt.strip() not in line for prompt in prompts for line in school))
        self.assertIn("d e f", school)
        self.assertIn("C, D, E", school)
        self.assertEqual(len(school), 2 * 376)

    def test_orders_laid_through_a_world(self):
        world = b"\n".join(b"line %d" % i for i in range(100))
        out = lp.laid(world, ["a b c", "x y z"]).split(b"\n")
        self.assertEqual(len(out), 102)
        self.assertEqual(out[33], b"a b c")
        self.assertEqual([x for x in out if not x.startswith(b"line")], [b"a b c", b"x y z"])

    def test_every_reference_closes_its_prompt(self):
        for label, prompt, reference in lp.rows():
            if label.split(":")[0] in ("close", "quote"):
                self.assertTrue(lp.closes(lp.unescaped(prompt), lp.unescaped(reference)), label)

    def test_the_school_keeps_back_the_same_pairs_either_way_round_and_no_answer(self):
        text, rows = lp.school(3)
        seen = [(p, r) for label, p, r in rows if label.startswith("seen")]
        unseen = [(p, r) for label, p, r in rows if label.startswith("unseen")]
        self.assertEqual((len(seen), len(unseen)), (84, 16))
        for prompt, reference in unseen:
            a, b = int(prompt[0]), int(prompt[4])
            self.assertNotIn(prompt + reference, text)                       # never shown
            self.assertNotIn("%d + %d = " % (b, a), text)                    # nor the other way round
            self.assertIn("= %s\n" % reference, text)                        # and its answer is heard from another pair
        for prompt, reference in seen:
            self.assertEqual(text.count(prompt + reference + "\n"), 3)       # each heard pair once a time over
        self.assertNotEqual(text[:840], text[840:1680])                      # and the times over differ in their order

    def test_a_school_of_three_operations_says_each_in_turn_and_keeps_back_the_same_pairs(self):
        text, rows = lp.school(2, "+-*")
        kinds = sorted(set(label.split(":")[0] for label, _, _ in rows))
        self.assertEqual(kinds, ["seen*", "seen+", "seen-", "unseen*", "unseen+", "unseen-"])
        self.assertIn("3 - 5 = -2\n", text)                                   # a difference below nought, with its minus
        self.assertNotIn("0 * ", text)                                        # no product of nought
        for label, prompt, reference in rows:
            said = (prompt + reference + "\n") in text
            self.assertEqual(said, label.startswith("seen"), label)
        self.assertEqual(text.split("\n")[:3], ["0 + 0 = 0", "0 - 0 = 0", "1 * 1 = 1"])

    def test_a_school_of_longer_numbers_says_one_pair_in_so_many(self):
        text, rows = lp.school(1, "+", 100, 29)
        lines = text.split("\n")[:-1]
        self.assertEqual(len(lines), 335)                                    # of the 10,000 pairs
        self.assertEqual(len(set(lines)), 335)
        for label, prompt, reference in rows:
            self.assertEqual((prompt + reference) in lines, label.startswith("seen"), label)
        unseen = [r for label, _, r in rows if label.startswith("unseen")]
        said_answers = set(line.split("= ")[1] for line in lines)
        self.assertEqual(len(unseen), 200)
        self.assertGreater(sum(1 for r in unseen if r not in said_answers), 20)   # numerals she will not have heard

    def test_a_school_in_words_never_says_the_panels_word_pairs(self):
        text, rows = lp.school(2, "w")
        asked = [(p, r) for label, p, r in lp.rows() if label.startswith("word")]
        unseen = [(p, r) for label, p, r in rows if label.startswith("unseen")]
        self.assertEqual(len(unseen), 11)                                     # six pairs, either way round (five plus five once)
        for prompt, reference in asked:
            self.assertIn((prompt, reference), unseen)
            self.assertNotIn(prompt, text)
            self.assertIn(" equals %s\n" % reference, text)                  # its answer heard from another pair
        self.assertEqual(text.split("\n")[0], "zero plus zero equals zero")

    def test_labels_are_distinct(self):
        labels = [r[0] for r in lp.rows()]
        self.assertEqual(len(labels), len(set(labels)))


class Ruler(unittest.TestCase):
    def test_closing_is_innermost_first(self):
        self.assertTrue(lp.closes("f(g[1", "])"))
        self.assertFalse(lp.closes("f(g[1", ")]"))
        self.assertFalse(lp.closes("f(g[1", "]"))
        self.assertTrue(lp.closes("f(g[1", ", 2] + h(3))"))   # more written before it closes, a mark opened and closed inside
        self.assertTrue(lp.closes("s = \"a(b", "\""))          # a mark inside a quotation is not open

    def test_an_answer_ends_where_the_reference_does(self):
        self.assertTrue(lp.ends_there("40\n", "40"))
        self.assertTrue(lp.ends_there("40, 41", "40"))
        self.assertFalse(lp.ends_there("400, batch", "40"))   # a longer numeral is another number
        self.assertFalse(lp.ends_there("40.5", "40"))
        self.assertTrue(lp.ends_there("40.", "40"))           # a full stop after it is not a part of it
        self.assertFalse(lp.ends_there("threefold", "three"))
        self.assertTrue(lp.ends_there("]]\n", "]]"))

    def test_a_wrong_close_breaks_and_an_unfinished_one_does_not(self):
        self.assertEqual(lp.marks(lp.left_open("f(g[1"), ")]"), "broke")
        self.assertEqual(lp.marks(lp.left_open("f(g[1"), ", 2"), "open")
        self.assertEqual(lp.marks(lp.left_open("f(g[1"), "])"), "closed")
        self.assertEqual(lp.marks(lp.left_open("s = \"a"), ") b\""), "closed")  # a mark inside a quotation closes nothing

    def test_the_world_is_read_at_the_places_a_prompt_would_stop(self):
        got = lp.world("x = f(a, b)\ny = g(c\n      , d)\n  z = h(e)\n")
        self.assertEqual(got, {"closed": 2, "broke": 0, "open": 1})   # after a and b; after c the line ends first; the indented line is not read
        self.assertEqual(lp.world("x = f(a]\n")["broke"], 1)

    def test_rows_cut_from_a_world_carry_its_own_continuation(self):
        text = "x = f(a, b)\ny = g(c, [d\n      , e])\n"
        rows = lp.cut(text, 8)
        self.assertEqual([r[1] for r in rows], ["x = f(a", "x = f(a, b", "y = g(c", "y = g(c, [d"])
        self.assertEqual(rows[0][2], ", b)\\ny = ")           # one mark open: nine symbols of the world, its line end written out
        table = [(label, prompt, reference, reference) for label, prompt, reference in rows]
        got = dict(lp.read(table))["open"]
        self.assertEqual((got["closed"], got["world_closed"], got["broke"], got["world_broke"]), (2, 2, 0, 0))

    def test_worlds_mixed_keep_every_octet_in_order_and_end_each_share_at_a_line(self):
        a = b"".join(b"prose line %d\n" % i for i in range(40))
        b = b"".join(b"%d + %d = %d\n" % (i, i, i + i) for i in range(10))
        mixed = lp.mix([a, b], 4)
        lines = mixed.splitlines(True)
        self.assertEqual(b"".join(l for l in lines if l.startswith(b"prose")), a)      # every octet of each, in its order
        self.assertEqual(b"".join(l for l in lines if not l.startswith(b"prose")), b)
        self.assertTrue(all(l.endswith(b"\n") for l in lines))                         # a share ends at a line's end
        self.assertTrue(0 < mixed.find(b" + ") < len(mixed) // 2)                      # the worlds take turns
        self.assertEqual(lp.mix([a], 1), a)

    def test_a_write_is_read_by_kind(self):
        table = [("sum1:0", "2 + 3 = ", "5\\n", "5"), ("sum1:1", "4 + 4 = ", "9 ", "8"), ("sum1:2", "1 + 1 = ", "two", "2"),
                 ("close:0", "f(x", ") + 1", ")"), ("close:1", "a[i", " + 1", "]")]
        got = dict(lp.read(table))
        self.assertEqual((got["sum1"]["rows"], got["sum1"]["exact"], got["sum1"]["numeral"]), (3, 1, 2))
        self.assertEqual((got["close"]["exact"], got["close"]["closed"]), (1, 1))
        self.assertEqual(got["sum1"]["right"] * 1000 // got["sum1"]["places"], 333)


if __name__ == "__main__":
    unittest.main()
