#!/usr/bin/env python3
"""The places an unfolded product's record takes over its plain record's, by the operand's width (2,000 drawn products a width)."""
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "tools"))
import unfold_world as u  # noqa: E402

rng = random.Random(1)
for w in range(1, 8):
    unfolded = plain = 0
    for _ in range(2000):
        a, m = rng.randrange(0 if w == 1 else 10 ** (w - 1), 10 ** w), rng.randrange(10)
        question, rest = u.product_record(a, m)
        unfolded += len(question + rest) + 1
        plain += len(question) + len(str(a * m)) + 1
    print(f"width {w}: {unfolded / plain:.2f}")
