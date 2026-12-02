"""What her head's two results follow in the arm's next lines (trained widths and all): tests of single relations, counts only."""
import re, sys, collections
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "tools"))
import unfold_world as U
SRC = sys.argv[1]
cell = lambda s: s.strip().replace(" ✓", "").strip().strip("`")
questions, rows, section = {}, [], None
for l in open(SRC, encoding="utf-8", errors="replace"):
    l = l.rstrip("\n")
    if l.startswith("## "):
        section = l; continue
    if not l.startswith("| unfold:product-"):
        continue
    parts = l.split(" | ")
    rid = parts[0].strip("| ").strip()
    if section.startswith("## Chains from the bare question"):
        questions[rid] = cell(parts[1])
    elif section.startswith("## One line at a time"):
        rows.append((rid, cell(parts[1]), cell(parts[2])))
def words(line):
    w = line.split(" ")
    if len(w) in (5, 6) and w[1] == "*" and w[3] == "+":
        return w[0], w[2], w[4], (w[5] if len(w) == 6 else "")
T = collections.defaultdict(collections.Counter)
for rid, ref, wrote in rows:
    g = re.match(r"(unfold:product-w(\d+):h\d+):l(\d+)", rid)
    base, width, li = g.group(1), int(g.group(2)), int(g.group(3))
    q = questions[base]; x, m = int(q.split(" ")[0]), int(q.split(" ")[2])
    chain, ans = U.product_chain(x, m)
    if li >= len(chain) or m < 2:
        continue
    Xa, c_in = (str(x), 0) if li == 0 else (words(chain[li - 1])[0], int(words(chain[li - 1])[2]))
    ww, rw = words(wrote), words(ref)
    if ww is None or not (ww[2].isdigit() and len(ww[2]) == 1 and ww[3][:1].isdigit()) or len(Xa) < 2:
        continue
    xd, nx = int(Xa[-1]), int(Xa[-2])
    c, e = int(ww[2]), int(ww[3][0])
    grp = "trained" if width in (2, 3, 5) else "unseen"
    for name in (grp, "all"):
        t = T[name]
        t["lines (m>=2, a next digit stands)"] += 1
        t["carry = the reference's"] += c == int(rw[2])
        t["digit = the reference's"] += e == int(rw[3][0])
        t["carry = tens of consumed*m"] += c == (xd * m) // 10
        t["carry = tens of next*m (the digit on her line)"] += c == (nx * m) // 10
        t["carry = tens of consumed*m + carry in"] += c == (xd * m + c_in) // 10
        t["carry = the carry in (the old carry kept)"] += c == c_in
        t["digit = units of consumed*m"] += e == (xd * m) % 10
        t["digit = units of next*m"] += e == (nx * m) % 10
        t["digit = the consumed digit"] += e == xd
        t["digit = the next digit"] += e == nx
        t["digit = the settled digit behind it (repeats)"] += len(ww[3]) > 1 and ww[3][0] == ww[3][1]
        t["digit = units of m + her carry"] += e == (m + c) % 10
        t["carry chance (reference carry's commonest value share)"] += 0
for name in ("trained", "unseen", "all"):
    print(name)
    for k, v in T[name].items():
        print(f"  {k:55s} {v}")
