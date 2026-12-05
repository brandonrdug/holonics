#!/usr/bin/env python3
"""The kernel's target rows (the lead, December 5): each row one written place `at=P`, so her reverse returns from that place's
comparison alone. targets.tsv: 17 prose rows of the prose panel (every twelfth) with her own 64 written places and with the reference's,
at written places 4, 16, 32, 56. targets_media.tsv: the persistence panel's books, code, raster and wave prompts (hex) with their
references, at places 4, 29, 60, 120 past the prompt. usage: build_targets.py WRITES PERSIST"""
import sys
rows = [l.rstrip("\n").split("\t") for l in open(sys.argv[1], newline="\n", errors="surrogateescape")]
with open("targets.tsv", "w") as out:
    for lab, prompt, wrote, ref in rows[:200:12]:
        P = len(prompt.replace("\\n", "\n").encode(errors="surrogateescape"))
        for who, cont in (("write", wrote), ("ref", ref)):
            for k in (4, 16, 32, 56): out.write(f"{who}:{lab}:{k}\t{prompt}\t{cont.replace(chr(9), ' ')[:64]}\tat={P + k}\n")
with open("targets_media.tsv", "w") as out:
    for lab, p, r in (l.rstrip("\n").split("\t") for l in open(sys.argv[2])):
        kind = lab.split(":")[1]
        if kind in ("raster", "wave", "books", "code"):
            for k in (4, 29, 60, 120): out.write(f"{kind}:{lab.split(':')[2]}:{k}\t{p}\t{r}\tat={len(p[4:]) // 2 + k}\n")
