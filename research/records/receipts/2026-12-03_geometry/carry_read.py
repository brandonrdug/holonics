"""The carry read of the geometry record, section 3: her face at each answer place of the lined sums and differences, by the
place's count from the answer's end and whether a carry (a borrow) came into it, on the written digit, on the digit one step
back (the digit had the carry not come) and one step past. A ruler on the host.

    python3 carry_read.py CODEC ROWS PROMPTS

ROWS is the lined panel's rows (as `ring_ruler.rows` reads them), PROMPTS the panel's file (label, prompt, reference, ...).
"""
import collections
import os
import re
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ring_ruler as rr  # noqa: E402


def main(codec, rows_path, prompts_path):
    perm = [int(t) for t in open(codec).read().split("\n")[1].split()]
    digit = {perm.index(48 + n): n for n in range(10)}
    cls = {n: perm.index(48 + n) for n in range(10)}
    prompts = {w[0]: w[1] for w in (line.rstrip("\n").split("\t") for line in open(prompts_path))}
    label, _, x, _ = rr.rows(rows_path)
    logp = np.load(rows_path)["logp"] if rows_path.endswith(".npz") else None
    if logp is None:
        from n1_walk import load_parts

        logp = load_parts(rows_path, None)[3]
    P = np.exp2(logp)
    v = np.array([digit.get(int(c), -1) for c in x])
    pos = rr.place_from_end(v)
    recs = []
    for i, lab in enumerate(label):
        lab = str(lab)
        if v[i] < 0 or not (":sum:" in lab or ":difference:" in lab):
            continue
        m = re.match(r"\s*(\d+)\s*([+-])\s*(\d+)\s*=", prompts[lab].split("\\n")[-1])
        a, op, b = int(m.group(1)), m.group(2), int(m.group(3))
        lo = 10 ** int(pos[i])
        c = ((a % lo) + (b % lo)) // lo if op == "+" else int((a % lo) - (b % lo) < 0)
        recs.append((i, op, int(pos[i]), c, int(v[i])))
    print(len(recs), "answer digit places:", dict(collections.Counter((r[1], r[2], r[3]) for r in recs)))
    for op in "+-":
        step = -1 if op == "+" else 1
        for k in range(4):
            for c in (0, 1):
                sel = [r for r in recs if r[1] == op and r[2] == k and r[3] == c]
                if len(sel) < 5:
                    continue
                on = np.mean([P[r[0], cls[r[4]]] for r in sel])
                back = np.mean([P[r[0], cls[(r[4] + step) % 10]] for r in sel])
                past = np.mean([P[r[0], cls[(r[4] - step) % 10]] for r in sel])
                kind = "sum" if op == "+" else "difference"
                print(f"  {kind}, place {k} from the end, carry in {c}: {len(sel)} places; her face on the written digit {on:.3f}, "
                      f"one step back {back:.3f}, one step past {past:.3f}")


if __name__ == "__main__":
    main(*sys.argv[1:4])
