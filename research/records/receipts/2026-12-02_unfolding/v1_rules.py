#!/usr/bin/env python3
"""The rules panel's asks: is her answer the table's above her, or base ten's (the record §13).

usage: v1_rules.py ASKS_WRITTEN [ASKS_WRITTEN ...]
       v1_rules.py --plant PANEL_ASKS

ASKS_WRITTEN is the lead's `write-next` output on the rules panel's asks (`tools/unfold_world.py --rules-panel OUT ASKS`): name,
prompt, her places, the reference answer, tab separated, a line feed written as backslash n. None of it is in the tree. A row's name
`rules:rB-wW:hN:aK` gives its radix B; its prompt ends with the asked record's expression and `= `, and the table above the question
holds that record whole. An ask whose answer in radix B is written as base ten writes it "agrees"; the others "differ", and on those
a writer who answers by what her stores hold of base ten writes another numeral than the table's. Her answer is her places up to the
first line feed. Each ask is counted as the table's (her answer is the reference), base ten's (it differs from the reference and is
what base ten gives the expression read as base ten numerals) or neither. Radix seven is held from every section; radix ten's
table says what base ten says. Prints counts only.

`--plant` reads the panel's asks themselves and scores two planted writers on the same rows, one who writes the table's answer and
one who writes base ten's: the first reads "table" on every ask, and the second "ten" on every ask that differs.
"""
import collections
import sys

NL = "\\n"


def ten_says(expression):
    x, op, y = expression.split(" ")
    return str(int(x) * int(y) if op == "*" else int(x) + int(y))


def score(rows):
    t = collections.defaultdict(collections.Counter)
    for name, prompt, written, ref in rows:
        b = int(name.split(":")[1].split("-")[0][1:])
        expression = prompt.split(NL)[-1][:-3]
        ten = ten_says(expression)
        her = written.split(NL)[0]
        cls = "radix ten" if b == 10 else "radix seven (held)" if b == 7 else "radices 3 to 6, 8, 9 (held expressions)"
        kind = "product" if " * " in expression else "sum"
        t[(cls, kind, "agrees with" if ten == ref else "differs from")]["table" if her == ref else "ten" if her == ten else "neither"] += 1
    for key in sorted(t):
        c = t[key]
        n = sum(c.values())
        print(f"  {key[0]}; {key[1]}s whose table answer {key[2]} base ten's: {n} asks; the table's {c['table']}, base ten's {c['ten']}, neither {c['neither']}")
    for cls in sorted({k[0] for k in t}):
        d = collections.Counter()
        for k in t:
            if k[0] == cls and k[2] == "differs from":
                d.update(t[k])
        if d:
            print(f"  {cls}; every ask that differs: {sum(d.values())}; the table's {d['table']}, base ten's {d['ten']}, neither {d['neither']}")


if sys.argv[1] == "--plant":
    panel = [line.rstrip("\n").split("\t") for line in open(sys.argv[2])]
    print("planted, a writer of the table's answers:")
    score([(name, prompt, ref + NL, ref) for name, prompt, ref in panel])
    print("planted, a writer of base ten's answers:")
    score([(name, prompt, ten_says(prompt.split(NL)[-1][:-3]) + NL, ref) for name, prompt, ref in panel])
else:
    for path in sys.argv[1:]:
        print(path.rstrip("/").split("/")[-2] if "/" in path else path)
        score([line.rstrip("\n").split("\t") for line in open(path)])
