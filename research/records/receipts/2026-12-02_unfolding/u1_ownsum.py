"""Her own plain sums and differences in the control's free writes, by the operands' widths: counts only."""
import re, collections
import sys
SRC = sys.argv[1]
cell = lambda s: s.strip().replace(" ✓", "").strip().strip("`")
section = None
tab = collections.defaultdict(collections.Counter)
pat = re.compile(r"^(\d+) ([+-]) (\d+) = (\d+)$")
for l in open(SRC, encoding="utf-8", errors="replace"):
    l = l.rstrip("\n")
    if l.startswith("## "):
        section = l; continue
    if not l.startswith("| ") or section is None or "row |" in l or l.startswith("|---"):
        continue
    parts = l.split(" | ")
    if len(parts) < 4:
        continue
    text = cell(parts[-1].rstrip(" |"))
    for r in text.split("⏎")[1:-1]:
        mm = pat.match(r)
        if not mm:
            continue
        a, op, b, c = mm.group(1), mm.group(2), mm.group(3), mm.group(4)
        if (len(a) > 1 and a[0] == "0") or (len(b) > 1 and b[0] == "0"):
            continue
        v = int(a) + int(b) if op == "+" else int(a) - int(b)
        t = tab[(op, len(a), len(b))]
        t["records"] += 1
        t["whole"] += v >= 0 and str(v) == c
total = collections.Counter()
for k in sorted(tab):
    print(k, dict(tab[k]))
