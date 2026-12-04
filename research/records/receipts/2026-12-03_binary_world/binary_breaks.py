#!/usr/bin/env python3
"""Where her free binary chains first part from the page, by the field of the place (the lead's ask of December 3, 23:24Z).

usage: binary_breaks.py FORMS [FORMS ...]

Each FORMS is a `write-next` run's `forms.written` on the binary panel (label `binary:KIND-wN:hI`, prompt, her write, the
reference; tab separated, a line feed written as backslash n). None is in the tree. A reference is either a plain answer (a
product of one place) or a worked chain in the form `world::chain_product` and `world::sum_chain` write: a state line, its two
records, the next state line, ..., the answer line. For each row it finds the first place where her write and the reference
differ and names that place by its field:

- a state line: its settled digits (the newest, the older), its first operand (the strand of a product), its second operand (a
  product's multiplier), its carry, and the form between them; an operand's last place is named apart, since it is the digit the
  state's records take;
- a record (the first and the second under each state): its first operand, its second operand, its answer's leading digits and
  its answer's last digit, and the form;
- the answer line, and a plain answer, by its first digit and its later digits.

Prints, a FORMS file, the rows written whole by kind, the count of first departures a kind and a field, the mean count of states
whole before the departure, and the first departures of each kind (prompt, the reference's line so far, its symbol, hers).
"""
import collections, sys


def operand(name, digits):
    """Labels for an operand's places: the last place apart (the digit the records take)."""
    if not digits:
        return []
    return [f"{name}, earlier places"] * (len(digits) - 1) + [f"{name}, last place"]


def answer(name, digits):
    if len(digits) == 1:
        return [f"{name}, one digit"]
    return [f"{name}, leading digits"] * (len(digits) - 1) + [f"{name}, last digit"]


def fields(text):
    """(k, label, state) for each place k of the reference text, state the count of state lines begun before k."""
    out, at, states, rec = [], 0, 0, 0
    lines = text.split("\n")
    if len(lines) == 1:
        return [(k, "plain answer, first digit" if k == 0 else "plain answer, later digits", 0) for k in range(len(text))]
    for i, line in enumerate(lines):
        if i == 0:
            assert line == "", line
            out.append((0, "the line feed after the question", 0))
            at = 1
            continue
        lab = []
        if " = " in line:
            rec += 1
            left, ans = line.split(" = ")
            u, op, v = left.split(" ")
            who = "record 1" if rec == 1 else "record 2"
            lab += [f"{who}: first operand"] * len(u) + ["form"] * 3 + [f"{who}: second operand"] * len(v) + ["form"] * 3
            lab += answer(f"{who}: answer", ans)
        elif " * " in line or " + " in line or " - " in line:
            states += 1
            rec = 0
            op = " * " if " * " in line else (" - " if " - " in line else " + ")
            head, second, carry = line.split(op) if op != " * " else (line.split(" * ")[0], *line.split(" * ")[1].split(" + "))
            pre = "first state" if states == 1 else "state"
            if " " in head:
                D, X = head.split(" ")
                lab += [f"{pre}: newest settled digit"] + [f"{pre}: older settled digits"] * (len(D) - 1) + ["form"]
            else:
                X = head
            first = "strand" if op == " * " else "first operand"
            sec = "multiplier" if op == " * " else "second operand"
            lab += operand(f"{pre}: {first}", X) + ["form"] * 3 + operand(f"{pre}: {sec}", second) + ["form"] * 3
            lab += [f"{pre}: carry"] * len(carry)
        else:
            lab += answer("answer line", line)
        assert len(lab) == len(line), (line, lab)
        for j, l in enumerate(lab):
            out.append((at + j, l, states))
        out.append((at + len(line), "line feed", states))
        at += len(line) + 1
    return out[:-1]


for path in sys.argv[1:]:
    cnt, whole, rows, ex, held = collections.defaultdict(collections.Counter), collections.Counter(), collections.Counter(), collections.defaultdict(list), collections.defaultdict(list)
    for line in open(path, errors="replace"):
        f = line.rstrip("\n").split("\t")
        if len(f) < 4 or not f[0].startswith("binary:"):
            continue
        kind = f[0].split(":")[1].split("-")[0]
        rows[kind] += 1
        w, r = f[2].replace("\\n", "\n"), f[3].replace("\\n", "\n")
        k = next((i for i in range(min(len(w), len(r))) if w[i] != r[i]), min(len(w), len(r)))
        if k >= len(r):
            whole[kind] += 1
            continue
        lab, st = next(((l, s) for (i, l, s) in fields(r) if i == k), ("past the reference", 0))
        cnt[kind][lab] += 1
        held[kind].append(max(st - 1, 0))
        if len(ex[kind]) < 6:
            ex[kind].append((f[1].strip(), repr(r[:k].split("\n")[-1]), repr(r[k]), repr(w[k] if k < len(w) else ""), lab))
    print(f"{path}: " + ", ".join(f"{k} {whole[k]} of {rows[k]} whole" for k in rows))
    for kind in rows:
        h = held[kind]
        print(f"  {kind}: states whole before the departure, mean {sum(h) / len(h):.2f} over {len(h)} rows")
        for lab, c in cnt[kind].most_common():
            print(f"    {c:3d}  {lab}")
        for e in ex[kind]:
            print("      ", *e)
