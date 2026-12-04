#!/usr/bin/env python3
"""What she hears across a word's boundary (a ruler; the lead, December 4): variants of the store's held prose rows (books, web, science,
theory; odd index), each changing one thing before a target word's first letter, read by the card's read-strand-tension; her code at the
target's first two letters in each variant against the original says what that thing was worth to her there, in bits.
  prev  the word before the target replaced by a word of the same length drawn from the same slice's other rows
  prev2 the word two before replaced the same way
  far   every place before the word before (and its space) replaced by another row's places of the same slice
  last  only the last letter of the word before replaced by another letter (what the letters at hand carry)
Targets: word starts at place 48 or later whose two words before are runs of 2 or more letters, up to 6 a row. usage: hear_build.py TABLE OUT"""
import sys, random, re
random.seed(5)
def unesc(s):
    out = []; i = 0
    while i < len(s):
        if s[i] == "\\" and i + 1 < len(s) and s[i + 1] in "nt\\": out.append({"n": "\n", "t": "\t", "\\": "\\"}[s[i + 1]]); i += 2
        else: out.append(s[i]); i += 1
    return "".join(out)
def esc(s): return s.replace("\\", "\\\\").replace("\n", "\\n").replace("\t", "\\t")
rows = []
for l in open(sys.argv[1]):
    lab, k, n = l.rstrip("\n").split("\t"); rows.append((lab, unesc(k + n)))
keep = ("books", "web", "science", "theory")
pool = {}
for i, (lab, s) in enumerate(rows):
    sl = lab.split(":")[1]
    if sl in keep and i % 2 == 0:
        for w in re.findall(r"(?<![A-Za-z])[a-z]{2,12}(?![A-Za-z])", s): pool.setdefault((sl, len(w)), []).append(w)
out = open(sys.argv[2], "w"); probes = open(sys.argv[2] + ".probes", "w"); n = 0
for i, (lab, s) in enumerate(rows):
    sl = lab.split(":")[1]
    if sl not in keep or i % 2 == 0 or not s.isascii(): continue
    out.write(f"{lab}#orig\t{esc(s[:-1])}\t{esc(s[-1])}\n")
    words = [(m.start(), m.end()) for m in re.finditer(r"[A-Za-z]+", s)]
    targets = []
    for j in range(2, len(words)):
        t = words[j][0]
        (a1, b1), (a2, b2) = words[j - 1], words[j - 2]
        if t >= 48 and b1 - a1 >= 2 and b2 - a2 >= 2 and s[b1:t] == " " and s[b2:a1] == " ": targets.append((t, a1, b1, a2, b2))
    random.shuffle(targets)
    others = [r for r in rows if r[0].split(":")[1] == sl and r[0] != lab and r[1].isascii()]
    for t, a1, b1, a2, b2 in sorted(targets[:6]):
        def swap(a, b):
            cands = [w for w in pool.get((sl, b - a), []) if w != s[a:b].lower()]
            w = random.choice(cands) if cands else None
            if w and s[a].isupper(): w = w[0].upper() + w[1:]
            return None if w is None else s[:a] + w + s[b:]
        v = {"prev": swap(a1, b1), "prev2": swap(a2, b2)}
        o = [r for r in others if len(r[1]) >= a1]
        v["far"] = (random.choice(o)[1][:a1 - 1] + s[a1 - 1:]) if o else None
        lc = s[b1 - 1]; alt = random.choice([c for c in "etaoinshrdlu" if c != lc.lower()])
        v["last"] = s[:b1 - 1] + (alt.upper() if lc.isupper() else alt) + s[b1:]
        for name, x in v.items():
            if x is None or len(x) != len(s): continue
            lb = f"{lab}#{t}#{name}"; out.write(f"{lb}\t{esc(x[:-1])}\t{esc(x[-1])}\n"); n += 1
            probes.write(f"{lab}\t{t}\t{name}\t{s[a2:b2]} {s[a1:b1]} {s[t:t+12]!r}\t{x[max(0, a2 - 4):t + 12]!r}\n")
print(f"variants {n}")
