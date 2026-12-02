#!/usr/bin/env python3
"""A1's rows by step of the chain (the record §11.8).

usage: a1_steps.py FORMS_WRITTEN

FORMS_WRITTEN is the lead's `write-next` output on the worked chains' asks (name, the chain up to an ask, her three places, the
reference answer; tab separated, a line feed written as backslash n). It is not in the tree. An answer agrees where her places
open with the reference answer and a line feed. Prints counts only.
"""
import collections
import sys

NL = "\\n"
rows = [line.rstrip("\n").split("\t") for line in open(sys.argv[1])]
tally = lambda: collections.defaultdict(lambda: [0, 0])
width_p, width_s, step_p, step_s, carry_p, chains, first = tally(), tally(), tally(), tally(), tally(), {}, {}
units, tens, two = 0, 0, 0
off = collections.Counter()
held_pairs = collections.Counter()
for name, prompt, written, ref in rows:
    width = int(name.split("-w")[1].split(":")[0])
    k = int(name.rsplit(":a", 1)[1])
    step = k // 2
    lines = prompt.split(NL)
    ask = lines[-1]
    ok = written.startswith(ref + NL)
    her = written.split(NL)[0]
    chain = name.rsplit(":a", 1)[0]
    chains[chain] = chains.get(chain, True) and ok
    if step == 0:
        first[chain] = first.get(chain, True) and ok
    label = ("first", "second", "third", "later")[min(step, 3)]
    if " * " in ask:
        for t, key in ((width_p, width), (step_p, label)):
            t[key][0] += ok
            t[key][1] += 1
        if ask in ("7 * 3 = ", "8 * 7 = "):
            held_pairs[(ask.strip(" ="), "agrees" if ok else "differs")] += 1
        if step > 0:
            carry = int(lines[-2].rsplit("+ ", 1)[1])
            key = "carry 0 above" if carry == 0 else "carry above"
            carry_p[key][0] += ok
            carry_p[key][1] += 1
            if not ok and len(ref) == 2 and len(her) == 2:
                two += 1
                units += her[1] == ref[1]
                tens += her[0] == ref[0]
    else:
        for t, key in ((width_s, width), (step_s, label)):
            t[key][0] += ok
            t[key][1] += 1
        if not ok:
            off[int(her) - int(ref) if her.isdigit() else "no digits"] += 1


def show(title, t, order=None):
    print(title)
    for key in order or sorted(t):
        if key in t:
            print(f"  {key}: {t[key][0]} of {t[key][1]}")


steps = ("first", "second", "third", "later")
print(f"rows {len(rows)}")
show("products by width", width_p)
show("sums by width", width_s)
show("products by step", step_p, steps)
show("sums by step", step_s, steps)
show("products past the first step, by the carry in the state above", carry_p)
print(f"two-digit products past the first step that differ and were written as two digits: {two}; units agree {units}, tens agree {tens}")
print("sums that differ, her number less the reference:", dict(sorted(off.items(), key=lambda kv: -kv[1])))
print("the world's two held one-place products among the asks:", dict(held_pairs))
by_width, first_width = tally(), tally()
for chain, ok in chains.items():
    width = int(chain.split("-w")[1].split(":")[0])
    by_width[width][0] += ok
    by_width[width][1] += 1
    first_width[width][0] += first[chain]
    first_width[width][1] += 1
show("chains whose every answer agrees, by width", by_width)
show("chains whose first step's two answers agree, by width", first_width)
