#!/usr/bin/env -S python3 -I
"""Controls for conversions.py: a byte or a short promoted to int, a _BitInt value dragged out by a plain literal, and an enum
constant (an int) are each named at their line; a _BitInt sum that keeps its width, an unsigned sum, a _BitInt literal and a
truth value read by && are passed."""
import os
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import conversions  # noqa: E402

SOURCE = """typedef unsigned _BitInt(5) u5;
typedef unsigned int u32;
u32 byte_sum(unsigned char a, unsigned char b) { return (u32)(a + b); }
u32 short_sum(unsigned short a, unsigned short b) { return (u32)(a * b); }
u5 dragged(u5 a) { return (u5)(a + 1); }
enum { WIDE = 1u << 3 };
u5 kept(u5 a, u5 b) { return a + b; }
u32 plain(u32 a, u32 b) { return a + b; }
u5 bitint_literal(u5 a) { return a + 1uwb; }
_Bool truth(_Bool a, _Bool b) { return a && b; }
"""
WANT = {3, 4, 5, 6}

with tempfile.TemporaryDirectory() as d:
    path = os.path.join(d, "control.c")
    with open(path, "w") as f:
        f.write(SOURCE)
    os.chdir(d)
    got = {line for _, line, _, _ in conversions.casts("control.c")}
assert got == WANT, f"named lines {sorted(got)}, want {sorted(WANT)}"
print("conversions controls: ok")
