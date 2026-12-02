#!/usr/bin/env python3
"""A5's panel: each later product ask under a region of her world's kind and one or two lines of a chain (the record §11.8).

usage: a5_panel.py PANEL_WORKED_ASKS > PANEL_FRAME

PANEL_WORKED_ASKS is the lead's panel of the worked chains' asks. Each row is the ask under four plain product records (drawn
from the row's name) and then the step's sum record, or the state, or the state and one more plain record, or the sum record and
the state.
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
    lines = prompt.split(NL)
    total, state, ask = lines[-3], lines[-2], lines[-1]
    h = zlib.crc32(name.encode())
    plain = []
    for _ in range(5):
        width = (1, 2, 3, 5)[h % 4]
        low = 0 if width == 1 else 10 ** (width - 1)
        x = low + (h // 4) % (10 ** width - low)
        y = (h // 400000) % 10
        plain.append(f"{x} * {y} = {x * y}")
        h = zlib.crc32(str(h).encode())
    parts = {
        "f-sum": plain[:4] + [total],
        "f-state": plain[:4] + [state],
        "f-state-plain": plain[:4] + [state, plain[4]],
        "f-sum-state": plain[:4] + [total, state],
    }
    for part, behind in parts.items():
        print(f"frame:{part}:{tag}\t{NL.join(behind + [ask])}\t{ref}")
