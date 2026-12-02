"""The head's step in her next lines (U1, the chain given through a line): which operand her two results follow.
Reads the lead's file of writes; prints counts only."""
import re, sys, collections
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "tools"))
import unfold_world as U

SRC = sys.argv[1]
rows = [l.rstrip("\n") for l in open(SRC, encoding="utf-8", errors="replace")]
cell = lambda s: s.strip().replace(" ✓", "").strip().strip("`")
questions, lines_ = {}, []
section = None
for l in rows:
    if l.startswith("## "):
        section = l
        continue
    if not l.startswith("| unfold:product-"):
        continue
    parts = l.split(" | ")
    rid = parts[0].strip("| ").strip()
    if section.startswith("## Chains from the bare question"):
        questions[rid] = cell(parts[1])
    elif section.startswith("## One line at a time"):
        lines_.append((rid, cell(parts[1]), cell(parts[2].split(" | ")[0])))

def words(line):
    w = line.split(" ")
    # X * m + c D
    if len(w) in (5, 6) and w[1] == "*" and w[3] == "+":
        return w[0], w[2], w[4], (w[5] if len(w) == 6 else "")
    return None

tab = collections.defaultdict(lambda: collections.Counter())
for rid, ref, wrote in lines_:
    m_ = re.match(r"(unfold:product-w(\d+):h\d+):l(\d+)", rid)
    base, width, li = m_.group(1), int(m_.group(2)), int(m_.group(3))
    q = questions[base]
    x, m = int(q.split(" ")[0]), int(q.split(" ")[2])
    chain, ans = U.product_chain(x, m)
    allr = chain + [ans]
    assert allr[li] == ref, (rid, allr, ref)
    group = "trained" if width in (1, 2, 3, 5) else f"w{width}"
    if li >= len(chain):
        continue  # the answer line: read apart
    # the state the step leaves from: the line above (or the question)
    if li == 0:
        Xa, c_in = str(x), 0
    else:
        Xa, _, c_in, _ = words(chain[li - 1]); c_in = int(c_in)
    xd = int(Xa[-1])              # the digit this step consumes
    nxt = int(Xa[-2]) if len(Xa) > 1 else None  # the digit left at the strand's end on her own line
    rw, ww = words(ref), words(wrote)
    t = tab[group]
    t["lines"] += 1
    if ww is None:
        t["not a state line"] += 1
        continue
    c_ref, e_ref = int(rw[2]), rw[3][0]
    ok_c = ww[2] == rw[2]
    ok_e = ww[3][:1] == e_ref
    t["read"] += 1
    t["carry agrees"] += ok_c
    t["settled digit agrees"] += ok_e
    t["both"] += ok_c and ok_e
    t["strand X' whole"] += ww[0] == rw[0]
    t["strand kept whole (one step behind)"] += ww[0] == Xa
    t["multiplier agrees"] += ww[1] == rw[1]
    t["settled digits behind agree"] += ww[3][1:] == rw[3][1:]
    both = ww[2] + ww[3][:1]
    if both.isdigit() and len(both) == 2:
        v = int(both)
        t["her pair is a digit of the strand times m, plus the carry in"] += any(v == int(d) * m + c_in for d in Xa)
        if nxt is not None and nxt != xd:
            t["  lines whose next digit differs from the consumed"] += 1
            t["  her pair follows the next digit (the one left on her line)"] += v == nxt * m + c_in
            t["  her pair follows the consumed digit"] += v == xd * m + c_in
        t["her pair is the consumed digit times m, carry in dropped"] += (v == xd * m) and c_in != 0
        t["lines with a carry in"] += c_in != 0
        t["both, with a carry in"] += (ok_c and ok_e) and c_in != 0
        t["both, with no carry in"] += (ok_c and ok_e) and c_in == 0
        t["lines with no carry in"] += c_in == 0
    for mm in (0, 1):
        if m == mm:
            t[f"m={mm} lines"] += 1
            t[f"m={mm} settled digit agrees"] += ok_e
            t[f"m={mm} carry agrees"] += ok_c
    if m >= 2:
        t["m>=2 lines"] += 1
        t["m>=2 both"] += ok_c and ok_e
        t["m>=2 settled digit agrees"] += ok_e
        t["m>=2 carry agrees"] += ok_c
for g in ("trained", "w4", "w6", "w7"):
    print(g)
    for k, v in tab[g].items():
        print(f"  {k:70s} {v}")
