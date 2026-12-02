"""The control's plain products on the same questions, and the arm's answer lines: counts only."""
import re, sys, collections
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "tools"))
import unfold_world as U
SRC = sys.argv[1]
cell = lambda s: s.strip().replace(" ✓", "").strip().strip("`")
section = None
ctl = collections.defaultdict(collections.Counter)
arm_first = collections.defaultdict(collections.Counter)
questions = {}
ans_rows = []
for l in open(SRC, encoding="utf-8", errors="replace"):
    l = l.rstrip("\n")
    if l.startswith("## "):
        section = l; continue
    if not l.startswith("| unfold:product-"):
        continue
    parts = l.split(" | ")
    rid = parts[0].strip("| ").strip()
    if section.startswith("## Chains from the bare question"):
        q = cell(parts[1]); questions[rid] = q
        x, m = int(q.split(" ")[0]), int(q.split(" ")[2])
        w = len(str(x))
        control = cell(parts[4].rstrip(" |")).split("⏎")[0]
        c = ctl[w]
        c["rows"] += 1
        c["whole"] += control == str(x * m)
        ref = str(x * m)
        if len(control) == len(ref):
            c["same length"] += 1
            c["places"] += len(ref)
            c["places agree"] += sum(a == b for a, b in zip(control, ref))
            c["last place agrees"] += control[-1] == ref[-1]
            c["first place agrees"] += control[0] == ref[0]
        if m >= 2:
            c["m>=2 rows"] += 1
            c["m>=2 whole"] += control == str(x * m)
            c["m>=2 units digit agrees"] += control[-1:] == ref[-1]
        # the arm's first chain line from the bare question
        arm = cell(parts[3]).split("⏎")
        chain, ans = U.product_chain(x, m)
        if chain and m >= 2:
            a = arm_first[w]
            a["rows m>=2"] += 1
            first = arm[1] if len(arm) > 1 and arm[0] == "" else ""
            ww = first.split(" ")
            rw = chain[0].split(" ")
            if len(ww) == 6 and ww[1] == "*" and ww[3] == "+":
                a["state lines"] += 1
                a["carry agrees"] += ww[4] == rw[4]
                a["settled digit agrees"] += ww[5][:1] == rw[5][:1]
                a["both"] += ww[4] == rw[4] and ww[5][:1] == rw[5][:1]
for w in sorted(ctl):
    print("control, plain product, width", w, dict(ctl[w]))
for w in sorted(arm_first):
    print("arm, first chain line from the bare question, width", w, dict(arm_first[w]))
