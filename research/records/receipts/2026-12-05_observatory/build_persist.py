#!/usr/bin/env python3
"""The persistence panel (the lead, December 5): 16 held documents of each of ten kinds she reads (books, web, science, theory, logic,
code, wikidata, acts, raster, wave), each a prompt of its first octets (96; a raster image's first 7 lines, 203 octets; a wave
document's 96 from its middle) and its next 256 octets as the reference, hex so any octet stands. Her writer continues each 256 places.
usage: build_persist.py STORE OUT"""
import sys
st, out = sys.argv[1:3]; o = open(out, "w"); n = 0
for sl in ("books", "web", "science", "theory", "logic", "code", "wikidata", "acts", "raster", "wave"):
    meta = [l.rstrip("\n").split("\t") for l in open(f"{st}/HELD_{sl}.tsv")][1:]
    data = open(f"{st}/HELD_{sl}.bin", "rb").read(); at = 0; k = 0
    for d, title, text, *_ in meta:
        title, text = int(title), int(text); body = data[at + title: at + title + text]; at += title + text
        pl = 203 if sl == "raster" else 96
        b = body[len(body) // 2:] if sl == "wave" else body
        if len(b) < pl + 256 and sl != "raster": continue
        if sl == "raster" and len(b) < 400: continue
        p, r = b[:pl], b[pl:pl + 256]
        o.write(f"persist:{sl}:{d}\thex:{p.hex()}\thex:{r.hex()}\n"); n += 1; k += 1
        if k == 16: break
print(f"rows {n}")
