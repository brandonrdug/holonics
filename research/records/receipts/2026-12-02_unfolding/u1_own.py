"""Her own plain products in the control's free writes (questions she set herself), by the operand's width: counts only."""
import re, collections
import sys
SRC = sys.argv[1]
cell = lambda s: s.strip().replace(" ✓", "").strip().strip("`")
section = None
ctl = collections.defaultdict(collections.Counter)
arm = collections.defaultdict(collections.Counter)
pat = re.compile(r"^(\d+) \* (\d) = (\d+)$")
for l in open(SRC, encoding="utf-8", errors="replace"):
    l = l.rstrip("\n")
    if l.startswith("## "):
        section = l; continue
    if not l.startswith("| ") or section is None or "row |" in l or l.startswith("|---"):
        continue
    parts = l.split(" | ")
    if len(parts) < 4:
        continue
    cols = {"control": cell(parts[-1].rstrip(" |")), "arm": cell(parts[-2])}
    for who, text in cols.items():
        recs = text.split("⏎")[1:-1]  # her own records: after her answer, before the cut tail
        for r in recs:
            mm = pat.match(r)
            if not mm:
                continue
            x, m, c = mm.group(1), int(mm.group(2)), mm.group(3)
            if len(x) > 1 and x[0] == "0":
                continue
            t = (ctl if who == "control" else arm)[len(x)]
            t["records"] += 1
            t["whole"] += int(x) * m == int(c)
            if m >= 2 and int(x) % 10 >= 2:
                t["m>=2, last digit>=2"] += 1
                t["  whole"] += int(x) * m == int(c)
                t["  last place agrees"] += c[-1] == str(int(x) * m)[-1]
for who, tab in (("control", ctl), ("arm", arm)):
    for w in sorted(tab):
        print(who, "her own plain products, operand width", w, dict(tab[w]))
