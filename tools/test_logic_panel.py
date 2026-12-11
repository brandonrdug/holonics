"""Tests of tools/logic_panel.py, the panel of fixed conventions and its ruler.

    python3 -m unittest tools/test_logic_panel.py

The panel's rows are checked against the arithmetic they ask, and the ruler against writes made by hand.
"""
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import logic_panel as lp  # noqa: E402


class Panel(unittest.TestCase):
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

    def test_every_reference_closes_its_prompt(self):
        for label, prompt, reference in lp.rows():
            if label.split(":")[0] in ("close", "quote"):
                self.assertTrue(lp.closes(lp.unescaped(prompt), lp.unescaped(reference)), label)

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

    def test_a_write_is_read_by_kind(self):
        table = [("sum1:0", "2 + 3 = ", "5\\n", "5"), ("sum1:1", "4 + 4 = ", "9 ", "8"), ("sum1:2", "1 + 1 = ", "two", "2"),
                 ("close:0", "f(x", ") + 1", ")"), ("close:1", "a[i", " + 1", "]")]
        got = dict(lp.read(table))
        self.assertEqual((got["sum1"]["rows"], got["sum1"]["exact"], got["sum1"]["numeral"]), (3, 1, 2))
        self.assertEqual((got["close"]["exact"], got["close"]["closed"]), (1, 1))
        self.assertEqual(got["sum1"]["right"] * 1000 // got["sum1"]["places"], 333)


if __name__ == "__main__":
    unittest.main()
