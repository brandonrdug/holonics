#!/usr/bin/env python3
"""A4's panel: each product ask past a worked chain's first step, set deep in a region of her own world's kind (the record §11.8).

usage: a4_panel.py PANEL_WORKED_ASKS > PANEL_DEEP

PANEL_WORKED_ASKS is the lead's panel of the worked chains' asks. Each row here is the ask under 2, 4, 6, 8 or 12 plain product
records (operands of 1, 2, 3 and 5 places by one digit, drawn from the row's name), with nothing of a chain behind it.
"""
import sys
import zlib

NL = "\\n"
for line in open(sys.argv[1]):
    name, prompt, ref = line.rstrip("\n").split("\t")
    k = int(name.rsplit(":a", 1)[1])
    if k < 2 or k % 2:
        continue
    tag = name.split(":", 1)[1]
    ask = prompt.split(NL)[-1]
    h = zlib.crc32(name.encode())
    plain = []
    for _ in range(12):
        width = (1, 2, 3, 5)[h % 4]
        low = 0 if width == 1 else 10 ** (width - 1)
        x = low + (h // 4) % (10 ** width - low)
        y = (h // 400000) % 10
        plain.append(f"{x} * {y} = {x * y}")
        h = zlib.crc32(str(h).encode())
    for n in (2, 4, 6, 8, 12):
        print(f"deep:d-{n:02d}:{tag}\t{NL.join(plain[:n] + [ask])}\t{ref}")
