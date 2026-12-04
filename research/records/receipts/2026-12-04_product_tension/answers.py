#!/usr/bin/env python3
"""The product answer places of a worked table (a ruler's table maker, the lead, December 4): from write-cross-rows' worked rows, keep the
product records and give each its `at=` list, the places of every answer digit c of a line `a * b = c` (a, b, c digit runs; the record's
prompt and reference as one passage, a byte a place, as the codec reads these bytes). usage: answers.py RAW OUT"""
import re, sys
out = open(sys.argv[2], "w")
kept = lines = places = 0
for line in open(sys.argv[1]):
    w = line.rstrip("\n").split("\t")
    if ":product:" not in w[0]:
        continue
    text = (w[1] + w[2]).replace("\\n", "\n")
    at = []
    for m in re.finditer(r"(?<![0-9])([0-9]+) \* ([0-9]+) = ([0-9]+)", text):
        at.extend(range(m.start(3), m.end(3)))
        lines += 1
    at = [p for p in at if p > 0]
    if at:
        out.write(f"{w[0]}\t{w[1]}\t{w[2]}\tat={','.join(map(str, at))}\n")
        kept += 1
        places += len(at)
print(f"ANSWERS records={kept} lines={lines} places={places}")
