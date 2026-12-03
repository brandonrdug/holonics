#!/usr/bin/env python3
"""The worked arm's panels by step, one row a step (the record §11.10).

usage: u3_steps.py DIR [CONTROL_ASKS CONTROL_DEEP]

DIR holds the lead's `write-next` outputs after each step of the arm: `w_wasks_N/forms.written` (each ask of the worked chains
with the chain given, 3 places), `w_wdeep_N/forms.written` (A4's rows: a one-place product under 2 to 12 plain product records)
and `w_lcross_N/forms.written` (her world's lined panel of held records). CONTROL_ASKS and CONTROL_DEEP are the same two panels
written by the control (A1's and A4's reads). Rows are name, prompt, her places, the reference answer, tab separated, a line feed
written as backslash n. None of it is in the tree. An answer agrees where her places open with the reference answer and a line
feed. Prints counts only.
"""
import collections
import os
import sys

NL = "\\n"


def rows(path):
    return [line.rstrip("\n").split("\t") for line in open(path)] if os.path.exists(path) else None


def asks(path):
    r = rows(path)
    if r is None:
        return None
    step_p, later_s = collections.defaultdict(lambda: [0, 0]), [0, 0]
    two = units = tens = wind = 0
    for name, prompt, written, ref in r:
        k = int(name.rsplit(":a", 1)[1])
        step = min(k // 2, 3)
        ok = written.startswith(ref + NL)
        her = written.split(NL)[0]
        if " * " in prompt.split(NL)[-1]:
            step_p[step][0] += ok
            step_p[step][1] += 1
            if step > 0 and not ok and len(ref) == 2 and len(her) == 2 and her.isdigit():
                two += 1
                units += her[1] == ref[1]
                tens += her[0] == ref[0]
                wind += her[1] == ref[1] and abs(int(her[0]) - int(ref[0])) == 1
        elif step > 0:
            later_s[0] += ok
            later_s[1] += 1
    later = [sum(step_p[s][0] for s in (1, 2, 3)), sum(step_p[s][1] for s in (1, 2, 3))]
    return (f"products first {step_p[0][0]}/{step_p[0][1]} second {step_p[1][0]}/{step_p[1][1]} third {step_p[2][0]}/{step_p[2][1]} later {step_p[3][0]}/{step_p[3][1]}"
            f" | past the first {later[0]}/{later[1]} | sums past the first {later_s[0]}/{later_s[1]}"
            f" | two-digit products past the first that differ {two}: last digit kept {units}, leading kept {tens}, last kept and leading off by one {wind}")


def deep(path):
    r = rows(path)
    if r is None:
        return None
    part = collections.defaultdict(lambda: [0, 0])
    shape = collections.Counter()
    for name, prompt, written, ref in r:
        ok = written.startswith(ref + NL)
        part[name.split(":")[1]][0] += ok
        part[name.split(":")[1]][1] += 1
        her = written.split(NL)[0]
        if not ok and len(ref) == 2 and len(her) == 2 and her.isdigit():
            shape[("leading kept" if her[0] == ref[0] else "leading differs") + ", " + ("last kept" if her[1] == ref[1] else "last differs")] += 1
    total = [sum(v[0] for v in part.values()), sum(v[1] for v in part.values())]
    return " ".join(f"{k} {v[0]}/{v[1]}" for k, v in sorted(part.items())) + f" | all {total[0]}/{total[1]} | two-digit that differ: {dict(sorted(shape.items()))}"


def cross(path):
    r = rows(path)
    if r is None:
        return None
    kind = collections.defaultdict(lambda: [0, 0])
    for name, prompt, written, ref in r:
        kind[name.split(":")[1]][0] += written.startswith(ref)
        kind[name.split(":")[1]][1] += 1
    return " ".join(f"{k} {v[0]}/{v[1]}" for k, v in sorted(kind.items()))


d = sys.argv[1]
if len(sys.argv) > 3:
    print("control  asks:", asks(sys.argv[2]))
    print("control  deep:", deep(sys.argv[3]))
for n in range(1, 13):
    a = asks(f"{d}/w_wasks_{n}/forms.written")
    if a is None:
        break
    print(f"step {n}   asks:", a)
    print(f"step {n}   deep:", deep(f"{d}/w_wdeep_{n}/forms.written"))
    print(f"step {n}  cross:", cross(f"{d}/w_lcross_{n}/forms.written"))
