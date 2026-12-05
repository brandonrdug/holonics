#!/usr/bin/env python3
"""The observatory's panel (the lead, December 5): rows of every kind she reads, as hex octets so any octet stands: 24 held documents of
each slice of her store (192 octets from a document's text; a raster document whole, one image of 814 octets; a wave document's 192
octets from its middle), and her own writes on the prose panel at line L's step 74 (each prompt with her 64 written places, and the same
prompt with the reference's), so her writing is read as the same activity as her reading. usage: build.py STORE WRITES OUT"""
import sys
st, writes, out = sys.argv[1:4]
o = open(out, "w"); n = 0
def row(label, b):
    global n
    o.write(f"{label}\thex:{b[:-1].hex()}\thex:{b[-1:].hex()}\n"); n += 1
for sl in ("books", "web", "science", "theory", "logic", "code", "wikidata", "dialogue", "acts", "harness", "raster", "wave"):
    meta = [l.rstrip("\n").split("\t") for l in open(f"{st}/HELD_{sl}.tsv")][1:]
    data = open(f"{st}/HELD_{sl}.bin", "rb").read(); at = 0; k = 0
    for d, title, text, *_ in meta:
        title, text = int(title), int(text); body = data[at + title: at + title + text]; at += title + text
        if sl == "raster": b = body[:814]
        elif sl == "wave": m = len(body) // 2; b = body[m: m + 192]
        else: b = body[:192]
        if len(b) < 64: continue
        row(f"obs:{sl}:{d}", b); k += 1
        if k == 24: break
for l in open(writes, newline="\n", errors="surrogateescape"):
    lab, prompt, wrote, ref = l.rstrip("\n").split("\t")
    u = lambda s: s.replace("\\n", "\n").encode(errors="surrogateescape")
    row(f"write:{lab}", u(prompt) + u(wrote)); row(f"ref:{lab}", u(prompt) + u(ref)[:64])
print(f"rows {n}")
