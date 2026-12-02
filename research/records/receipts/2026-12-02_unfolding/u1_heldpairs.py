"""Which one-place products and which of a worked chain's records the world holds out (one expression in sixteen by its key),
on the first arm's panel questions. Counts only."""
import re, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "tools"))
import unfold_world as u
M = (1 << 64) - 1
def mix(z):
    z = (z + 0x9E3779B97F4A7C15) & M
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & M
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M
    return z ^ (z >> 31)
def fnv(b):
    h = 0xCBF29CE484222325
    for x in b:
        h = ((h ^ x) * 0x100000001B3) & M
    return h
def held(e): return mix(fnv(e.encode())) % 16 == 0
pairs = [(x, m) for x in range(10) for m in range(10) if held(f"{x} * {m}")]
print("held one-place products:", " ".join(f"{x}*{m}" for x, m in pairs), f"({len(pairs)} of 100)")
rows = {}
sec = None
for line in open(sys.argv[1], encoding="utf-8", errors="replace"):
    if line.startswith("## "):
        sec = line[3:].split(":")[0]
    mo = re.match(r"\| unfold:product-w(\d):h(\d+) \| `([^`]*)`", line)
    if mo and sec == "Chains from the bare question":
        rows.setdefault(int(mo.group(1)), {}).setdefault(int(mo.group(2)), mo.group(3))
for w in sorted(rows):
    qs = [rows[w][k] for k in sorted(rows[w])]
    drawn = sum(held(q[:-3]) for q in qs)
    P = PH = A = AH = clean = 0
    for q in qs:
        a, m = q[:-3].split(" * ")
        lines, _ = u.worked_chain(int(a), int(m))
        ok = True
        for l in lines:
            if " = " in l:
                e = l.split(" = ")[0]
                if "*" in e:
                    P += 1; PH += held(e); ok &= not held(e)
                else:
                    A += 1; AH += held(e)
        clean += ok
    print(f"width {w}: questions {len(qs)} (distinct {len(set(qs))}, held by key {drawn}), product records {P}, held among them {PH}, sum records {A}, held among them {AH}, chains with no held product record {clean}")
