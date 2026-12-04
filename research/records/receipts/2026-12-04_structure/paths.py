#!/usr/bin/env python3
"""Where each answer digit of a held sum hears from (a ruler; the lead, December 4): from `read-strand-states ... rows` (each open place's
contact row by tick and head: source place and share in millionths), at every answer digit of `a + b = v`, the share each tick and head
gives to the operand digits of its own column, of the columns below it (the carry's sources), of the columns above, to the signs and
spaces, and to the answer's own digits already written. Rows are the held sums written whole (`held96w.tsv`). Also each answer digit's
own written row for a few sums, so a reader sees the paths, not only their sums. usage: paths.py DIR [SHOW]"""
import sys, collections
d = sys.argv[1]; show = int(sys.argv[2]) if len(sys.argv) > 2 else 3
rows = collections.defaultdict(list)
for l in open(f"{d}/rows.tsv"):
    r, g, t, c = l.rstrip("\n").split("\t"); rows[int(r)].append(int(c))
labels = {}
for l in open(f"{d}/rows.tsv"):
    r, g, t, c = l.rstrip("\n").split("\t"); labels[int(r)] = g
shares = collections.defaultdict(list)
for l in open(f"{d}/shares.tsv"):
    r, tick, h, p, j, m = map(int, l.split("\t")); shares[(r, p)].append((tick, h, j, m))
table = [l.rstrip("\n").split("\t") for l in open(sys.argv[3] if len(sys.argv) > 3 else "held96w.tsv")]
acc = collections.defaultdict(lambda: collections.defaultdict(float)); cnt = collections.Counter()
for r, (lab, known, nxt) in enumerate(table):
    text = known + nxt; a, rest = text.split(" + "); b, v = rest.split(" = ")
    pa = {len(a) - 1 - k: k for k in range(len(a))}                     # column (0 = units) -> place
    pb = {len(b) - 1 - k: len(a) + 3 + k for k in range(len(b))}
    v0 = len(a) + 3 + len(b) + 3                                         # the answer's first place
    for k in range(len(v)):
        p, col = v0 + k, len(v) - 1 - k
        for tick, h, j, m in shares.get((r, p), []):
            if j in (pa.get(col), pb.get(col)): kind = "own column"
            elif any(j == pa.get(c) or j == pb.get(c) for c in range(col)): kind = "columns below"
            elif any(j == pa.get(c) or j == pb.get(c) for c in range(col + 1, 9)): kind = "columns above"
            elif v0 <= j < p: kind = "answer written"
            else: kind = "signs, spaces"
            acc[(col == 0, tick, h)][kind] += m / 1e6
        for tick in range(4):
            for h in range(4): cnt[(col == 0, tick, h)] += 1
kinds = ["own column", "columns below", "columns above", "answer written", "signs, spaces"]
print("share of each contact row, averaged over the answer digits of the 96 held sums (rows sum to 1 a tick and head)")
for units in (False, True):
    print(f"\n{'units digit' if units else 'digits above the units (a carry from below can reach them)'}")
    print("tick head  " + "  ".join(k.rjust(14) for k in kinds))
    for tick in range(4):
        for h in range(4):
            n = cnt[(units, tick, h)]
            if n: print(f"{tick:4d} {h:4d}  " + "  ".join(f"{acc[(units, tick, h)][k] / n:14.3f}" for k in kinds))
for r in range(min(show, len(table))):
    lab, known, nxt = table[r]; text = known + nxt; v0 = text.index(" = ") + 3
    print(f"\n{text}: each answer digit's largest sources at the last tick (place:symbol share), heads 0..3")
    for p in range(v0, len(text)):
        best = sorted([(m, h, j) for tick, h, j, m in shares.get((r, p), []) if tick == 3], reverse=True)[:6]
        print(f"  place {p} '{text[p]}': " + ", ".join(f"h{h} {j}:'{text[j] if j < len(text) else '?'}' {m / 1e6:.2f}" for m, h, j in best))
