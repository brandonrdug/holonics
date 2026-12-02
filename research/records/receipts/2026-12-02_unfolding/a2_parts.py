#!/usr/bin/env python3
"""A2's rows by the part of the chain that stands behind the ask (the record §11.8).

usage: a2_parts.py FORMS_WRITTEN

FORMS_WRITTEN is the lead's `write-next` output on A2's panel (`a2_panel.py`) or on A3's (`a3_panel.py`): name, the lines up to
an ask, her three places, the reference answer. It is not in the tree. Prints counts only.
"""
import collections
import sys

NL = "\\n"
tally = lambda: collections.defaultdict(lambda: [0, 0])
part_all, part_w, part_step, digit = tally(), tally(), tally(), tally()
order = []
for line in open(sys.argv[1]):
    name, prompt, written, ref = line.rstrip("\n").split("\t")
    part = name.split(":")[1]
    width = int(name.split("-w")[1].split(":")[0])
    step = min(int(name.rsplit(":a", 1)[1]) // 2, 3)
    if part not in order:
        order.append(part)
    ok = written.startswith(ref + NL)
    her = written.split(NL)[0]
    for t, key in ((part_all, part), (part_w, (part, width)), (part_step, (part, step))):
        t[key][0] += ok
        t[key][1] += 1
    if not ok and len(ref) == 2 and len(her) == 2 and " * " in prompt.split(NL)[-1]:
        digit[(part, "tens")][0] += her[0] == ref[0]
        digit[(part, "tens")][1] += 1
        digit[(part, "units")][0] += her[1] == ref[1]
        digit[(part, "units")][1] += 1
widths = sorted({w for _, w in part_w})
print("part behind the ask: agree of rows; by width", widths, "; by step (second, third, later)")
for part in order:
    a, n = part_all[part]
    by_w = "  ".join(f"{part_w[(part, w)][0]}/{part_w[(part, w)][1]}" for w in widths)
    by_s = "  ".join(f"{part_step[(part, s)][0]}/{part_step[(part, s)][1]}" for s in (1, 2, 3))
    print(f"  {part:14s} {a:3d} of {n}  {a / n:.2f}   {by_w}   |  {by_s}")
print("two-digit products that differ and were written as two digits: tens agree, units agree")
for part in order:
    if (part, "tens") in digit:
        print(f"  {part:14s} tens {digit[(part, 'tens')][0]} of {digit[(part, 'tens')][1]}, units {digit[(part, 'units')][0]} of {digit[(part, 'units')][1]}")
