#!/usr/bin/env python3
"""A3's panel: each product ask past a worked chain's first step, with the chain's opening taken away or changed (the record §11.8).

usage: a3_panel.py PANEL_WORKED_ASKS > PANEL_OPEN

PANEL_WORKED_ASKS is the lead's panel of the worked chains' asks (name, the chain up to an ask, the reference answer; tab
separated, a line feed written as backslash n). A chain opens with the question and the first state. The rows: the chain
without the question; without the first state; without both (the steps alone); with the question's own answer written on its
line; and the one step behind under two plain product records of her world's kind, drawn from the row's name, in place of the
chain's opening.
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
    question, state0, steps = lines[0], lines[1], lines[2:]
    a, m = (int(x) for x in question.rstrip(" =").split(" * "))
    h = zlib.crc32(name.encode())
    plain = []
    for _ in range(2):
        x, y = 10 + h % 90, 2 + (h // 90) % 8
        plain.append(f"{x} * {y} = {x * y}")
        h = zlib.crc32(str(h).encode())
    parts = {
        "o-no-question": [state0] + steps,
        "o-no-state": [question] + steps,
        "o-steps": steps,
        "o-answered": [question + str(a * m), state0] + steps,
        "o-plain-step": plain + steps[-4:],
    }
    for part, text in parts.items():
        print(f"open:{part}:{tag}\t{NL.join(text)}\t{ref}")
