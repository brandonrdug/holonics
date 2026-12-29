#!/usr/bin/env python3
"""Verify src/number/typed.h compile-fail checks and src/number/chart.{h,c} outward soundness."""
from decimal import Decimal, getcontext
import os
import subprocess
import sys
import tempfile

getcontext().prec = 600
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

NEG_CASES = [
    ("BitWidth + GrainShift",
     "void f(BitWidth a, GrainShift b) { (void)(a + b); }"),
    ("GrainWord + size_t",
     "void f(GrainWord a, size_t b) { (void)(a + b); }"),
    ("AxisPair = QuadCell",
     "void f(QuadCell q) { AxisPair a = q; (void)a; }"),
    ("BitWidth passed as GrainShift",
     "void f(BitWidth w) { (void)dyadic64_exact(1, w); }"),
    ("size_t passed as CardWord",
     "void f(size_t x) { (void)card_word_size(x); }"),
    ("LimbWord assigned to LaneMask",
     "void f(LimbWord w) { LaneMask m = w; (void)m; }"),
    ("Mass + Ticks",
     "void f(Mass m, Ticks t) { (void)(m + t); }"),
    ("Index = UnitCount",
     "void f(UnitCount u) { Index i = u; (void)i; }"),
]


def check_negative_compiles():
    for name, body in NEG_CASES:
        src = f'#include "number/typed.h"\n{body}\n'
        p = subprocess.run(
            ["clang", "-std=c23", "-fsyntax-only", "-I" + os.path.join(ROOT, "src"), "-x", "c", "-"],
            input=src, capture_output=True, text=True,
        )
        if p.returncode == 0:
            raise AssertionError(f"Negative test unexpectedly compiled: {name}")
        first_err = next((ln for ln in p.stderr.splitlines() if "error:" in ln), p.stderr.strip())
        print(f"NEG_OK [{name}]: {first_err.split('error:', 1)[-1].strip()}")


def dec_ln2():
    return Decimal(2).ln()


def dec_log2(num, den):
    return (Decimal(num) / Decimal(den)).ln() / dec_ln2()


def ref_values():
    ln2 = dec_ln2()
    refs = {f"ln2_g{g}": ln2 for g in (8, 16, 32, 64, 128, 256)}
    refs["ln_3_2_g64"] = (Decimal(3) / Decimal(2)).ln()
    refs["ln_near1_g64"] = (Decimal(1000001) / Decimal(1000000)).ln()
    refs["log2_pow2_100"] = Decimal(100)
    refs["log2_pow2_neg100"] = Decimal(-100)
    refs["log2_3_7_g64"] = dec_log2(3, 7)
    refs["log2_7_3_g64"] = dec_log2(7, 3)
    refs["log2_near1_g64"] = dec_log2(1000001, 1000000)
    refs["log2_2p80p1_g128"] = dec_log2((1 << 80) + 1, 1 << 80)
    refs["log2_2p200_3_g64"] = dec_log2(1 << 200, 3)
    refs["log2_3_2p200_g64"] = dec_log2(3, 1 << 200)
    refs["exp_1_g64"] = Decimal(1).exp()
    refs["exp_neg1_g64"] = Decimal(-1).exp()
    refs["pow2_5_4_g64"] = (Decimal(5) / Decimal(4) * ln2).exp()
    refs["log2add_3_5_g48"] = Decimal(3)
    refs["log2add_tail_g64"] = dec_log2((1 << 200) + 2, 1)
    return refs


def run_c_tests():
    with tempfile.TemporaryDirectory() as d:
        exe = os.path.join(d, "test_typed_chart")
        cmd = [
            "clang", "-std=c23", "-O1", "-g",
            "-Wall", "-Wextra", "-Werror", "-Wconversion", "-Wsign-conversion",
            "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
            "-I" + os.path.join(ROOT, "src"),
            os.path.join(ROOT, "src/number/number.c"),
            os.path.join(ROOT, "src/number/chart.c"),
            os.path.join(ROOT, "tests/test_typed_chart.c"),
            "-o", exe,
        ]
        subprocess.run(cmd, check=True)
        proc = subprocess.run([exe], capture_output=True, text=True)
        if proc.returncode != 0:
            raise AssertionError(f"test_typed_chart failed ({proc.returncode}):\n{proc.stdout}{proc.stderr}")
        out = proc.stdout
    refs = ref_values()
    checked = 0
    for line in out.splitlines():
        if line.startswith("ENC "):
            _, tag, g_s, lo_s, hi_s = line.split()
            g = int(g_s)
            scale = Decimal(2) ** (-g)
            lo = Decimal(int(lo_s)) * scale
            hi = Decimal(int(hi_s)) * scale
            true_v = refs[tag]
            if not (lo <= true_v <= hi):
                raise AssertionError(f"Soundness violation for {tag}: lo={lo} true={true_v} hi={hi}")
            width = hi - lo
            # Guard check: width stays tightly bounded by a few ULPs at target grain g.
            if width > Decimal(4) * scale:
                raise AssertionError(f"Enclosure too wide for {tag}: width={width} scale={scale}")
            print(f"ENC_OK {tag} g={g} width_ulps={int((int(hi_s) - int(lo_s)))}")
            checked += 1
        else:
            print(line)
    assert checked == len(refs), f"Expected {len(refs)} ENC lines, got {checked}"
    print(f"DECIMAL_SOUNDNESS ok checked={checked}")


def main():
    check_negative_compiles()
    run_c_tests()


if __name__ == "__main__":
    main()
