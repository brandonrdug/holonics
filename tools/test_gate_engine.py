"""Checks tools/gate_engine.sh's third step on a stand-in for the build (no card, no engine): the gate compares the read with the lap's
own; where LINE names REF_PLACES and REF_OUT, a gate that ends EQUAL writes the reference once and the next gate reads that many
places against it; a build whose read differs fails against the reference as against the lap's read; a gate that differs writes no
reference; and a reference read from another MEAN is set aside for the lap's own read."""
import os
import stat
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
GATE = os.path.join(HERE, "gate_engine.sh")
# W134's head line (tools/test_state_families.py): a state whose parts the families' check reads.
HEAD = "hnn-field-v14s 257 224 4 8 2 1088 4 4 3771 7 0 512 0 1 0 1 0 0 0 1 0 2 3"
STATE = "hnn-field-learner-v3 12 2115584 81 -\n" + HEAD + "\n" + " ".join(["128", "-256"] * 50) + "\n"
# The stand-in: the parity's and the training's lines for any section count, and a read whose rows are a place's own, so a read of fewer
# places is the first rows of a read of more (as `held_stretches` cuts a slice from its first stretch).
STUB = """#!/usr/bin/env bash
word=$3
case "$word" in
  parity-store) for k in 1 2 3; do echo "STORE_SECTION k=$k sites=40 code=$((k * 7)) regions_ms=1 deposit_ms=1 ms=1"; done; echo "STORE_PARITY_DONE sections=3 EQUAL";;
  train-store) for k in $(seq 1 24); do echo "STORE_SECTION k=$k sites=40 code=$((k * 7)) regions_ms=2 deposit_ms=2 ms=2"; done;;
  read-cavity) places=${12}; out=${15}; [ -e "$out" ] && { echo "refused: $out stands"; exit 1; }; mkdir -p "$out"
    echo "$places" >> "$(dirname "$0")/READS"
    for k in $(seq 1 "$places"); do printf 'P\\tcode\\t%s\\t%s\\n' "$k" "$((k * SALT))"; done > "$out/cavity.tsv";;
  *) echo "unknown word $word"; exit 2;;
esac
"""


def put(path, text):
    with open(path, "w") as f:
        f.write(text)


def get(path):
    with open(path) as f:
        return f.read()


class GateEngine(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        d = self.d = self.tmp.name
        for name in ("U0", "K", "C", "C2", "H"):
            put(os.path.join(d, name), name + "\n")
        os.mkdir(os.path.join(d, "S"))
        put(os.path.join(d, "S", "STORE.tsv"), "store\n")
        for name in ("FROM", "MEAN", "MEAN2"):
            put(os.path.join(d, name), STATE + ("" if name != "MEAN2" else "\n"))
        put(os.path.join(d, "LAP.log"), "".join(f"STORE_SECTION k={k} sites=40 code={k * 7} regions_ms=9 deposit_ms=9 ms=9\n" for k in range(1, 25)))
        os.mkdir(os.path.join(d, "READ"))
        put(os.path.join(d, "READ", "cavity.tsv"), "".join(f"P\tcode\t{k}\t{k * 3}\n" for k in range(1, 41)))
        self.bins = {}
        for name, salt in (("line", 3), ("other", 5)):
            os.mkdir(os.path.join(d, name))
            path = os.path.join(d, name, "athena")
            put(path, STUB.replace("SALT", str(salt)))
            os.chmod(path, os.stat(path).st_mode | stat.S_IXUSR)
            self.bins[name] = path

    def tearDown(self):
        self.tmp.cleanup()

    def gate(self, out, build="line", ref=False, mean="MEAN"):
        d = self.d
        line = os.path.join(d, f"LINE_{out}")
        words = {"U0": "U0", "S": "S", "K": "K", "C": "C", "C2": "C2", "H": "H", "FROM": "FROM", "LAP_LOG": "LAP.log", "MEAN": mean, "READ_OUT": "READ", "TRAINS": "FROM"}
        text = "".join(f"{k}={os.path.join(d, v)}\n" for k, v in words.items()) + "PLACES=40\n"
        if ref:
            text += f"REF_PLACES=4\nREF_OUT={os.path.join(d, 'REF')}\n"
        put(line, text)
        p = subprocess.run(["bash", GATE, line, self.bins[build], os.path.join(d, out)], capture_output=True, text=True)
        return p.returncode, p.stdout + p.stderr

    def reads(self, build="line"):
        path = os.path.join(self.d, build, "READS")
        return get(path).split() if os.path.exists(path) else []

    def test_the_laps_own_read_is_compared_and_no_reference_is_written_unasked(self):
        code, out = self.gate("g1")
        self.assertEqual(code, 0, out)
        self.assertIn("GATE_READ_AT places=40 against=lap", out)
        self.assertIn("GATE_READ cavity.tsv EQUAL", out)
        self.assertIn("GATE_ENGINE EQUAL", out)
        self.assertNotIn("GATE_REFERENCE", out)
        self.assertFalse(os.path.exists(os.path.join(self.d, "REF")))
        self.assertEqual(self.reads(), ["40"])

    def test_a_gate_that_ends_equal_writes_the_reference_and_the_next_reads_it(self):
        code, out = self.gate("g1", ref=True)
        self.assertEqual(code, 0, out)
        self.assertIn("GATE_READ_AT places=40 against=lap", out)
        self.assertIn("GATE_REFERENCE written places=4", out)
        self.assertEqual(get(os.path.join(self.d, "REF", "cavity.tsv")), "".join(f"P\tcode\t{k}\t{k * 3}\n" for k in range(1, 5)))
        code, out = self.gate("g2", ref=True)
        self.assertEqual(code, 0, out)
        self.assertIn("GATE_READ_AT places=4 against=reference", out)
        self.assertIn("GATE_ENGINE EQUAL", out)
        self.assertNotIn("GATE_REFERENCE", out)
        self.assertEqual(self.reads(), ["40", "4", "4"])

    def test_a_build_whose_read_differs_fails_against_the_reference(self):
        self.assertEqual(self.gate("g1", ref=True)[0], 0)
        code, out = self.gate("g2", build="other", ref=True)
        self.assertEqual(code, 1, out)
        self.assertIn("GATE_READ_AT places=4 against=reference", out)
        self.assertIn("GATE_READ cavity.tsv DIFFERS", out)
        self.assertIn("GATE_ENGINE DIFFERS", out)

    def test_a_gate_that_differs_writes_no_reference(self):
        code, out = self.gate("g1", build="other", ref=True)
        self.assertEqual(code, 1, out)
        self.assertIn("GATE_READ_AT places=40 against=lap", out)
        self.assertNotIn("GATE_REFERENCE", out)
        self.assertFalse(os.path.exists(os.path.join(self.d, "REF")))

    def test_a_reference_of_another_mean_is_set_aside_for_the_laps_read(self):
        self.assertEqual(self.gate("g1", ref=True)[0], 0)
        code, out = self.gate("g2", ref=True, mean="MEAN2")
        self.assertEqual(code, 0, out)
        self.assertIn("GATE_READ_AT places=40 against=lap", out)
        self.assertIn("GATE_REFERENCE unwritten", out)
        self.assertEqual(self.reads(), ["40", "4", "40"])


if __name__ == "__main__":
    result = unittest.main(exit=False, verbosity=0).result
    print(f"gate-engine controls: {result.testsRun - len(result.failures) - len(result.errors)} of {result.testsRun} hold")
    sys.exit(0 if result.wasSuccessful() else 1)
