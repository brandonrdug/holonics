#!/usr/bin/env python3
"""Her free chains read line by line against the world's step from her own lines (the record §11.9).

usage: answered_chain.py TOOLS FORMS_WRITTEN [--show N]

TOOLS is the tree's `tools` directory (for `unfold_world.worked_next`). FORMS_WRITTEN is the lead's `write-next` output on the
worked panel's bare questions (name, the question, what she wrote, the reference chain; tab separated, a line feed written as
backslash n). It is not in the tree. A row named `rules:rB-…` is the rules world's (the record §13): its prompt holds the table
above the question, and its numerals are read in radix B; every other row is read in radix ten. Each line she wrote is held against two lines: the world's step from the lines she wrote above
it, and the reference chain's line at that count. A record is read in two parts: its expression against the world's step (her
moves), and its answer against the world's answer to her own expression (her meeting). A chain's last line is left out where her
places ended inside it. Prints counts only; `--show N` prints N of her chains with each line's reading, for a message, never for
the tree.
"""
import collections
import sys

sys.path.insert(0, sys.argv[1])
import unfold_world as u  # noqa: E402

NL = "\\n"
show = int(sys.argv[sys.argv.index("--show") + 1]) if "--show" in sys.argv else 0


def kind_of(line, b=10):
    if u.read_worked(line, b) is not None:
        return "state"
    if u.read_record(line, "*", b) is not None:
        return "product"
    if u.read_record(line, "+", b) is not None:
        return "sum"
    return "answer"


def radix_of(name):
    return int(name.split(":")[1].split("-")[0][1:]) if name.startswith("rules:r") else 10


def read_chain(question, written, reference, b=10):
    """Each line she wrote under the question, as (kind, her line, the world's line, parts that differ, agrees with the reference)."""
    hers = (question + written.replace(NL, "\n")).split("\n")
    ref = (question + reference.replace(NL, "\n")).split("\n")
    out, ended = [], False
    for k in range(1, len(hers)):
        step = u.worked_next("\n".join(hers[:k]), b)
        if step is None or not step.startswith("\n"):
            break
        world, line = step[1:], hers[k]
        kind = kind_of(world, b)
        if k == len(hers) - 1 and line != world:
            break  # her places ended inside this line, or it is the line her places ended on
        differs = []
        if kind == "state":
            hers_f, world_f = u.read_worked(line, b), u.read_worked(world, b)
            if hers_f is None:
                differs = ["unread"]
            else:
                differs = [f for f, x, y in zip(("settled", "strand", "multiplier", "carry"), hers_f, world_f) if x != y]
        elif kind in ("product", "sum"):
            op = "*" if kind == "product" else "+"
            r = u.read_record(line, op, b)
            if r is None or r[2] is None:
                differs = ["unread"]
            else:
                if line.split(" = ")[0] != world.split(" = ")[0]:
                    differs.append("moves")
                if r[2] != (r[0] * r[1] if op == "*" else r[0] + r[1]):
                    differs.append("meeting")
        elif line != world:
            differs = ["answer"]
        out.append((kind, line, world, differs, k < len(ref) and line == ref[k]))
        if kind == "answer":
            ended = True
            break
    return out, ended, ref


rows = [line.rstrip("\n").split("\t") for line in open(sys.argv[2])]
tally = lambda: collections.defaultdict(lambda: [0, 0])
by_kind, by_kind_ref, below, below_ref = tally(), tally(), [0, 0], [0, 0]
moves, meeting = [0, 0], [0, 0]
slips = collections.Counter()
first = collections.Counter()
fields = collections.Counter()
meet_shape = collections.Counter()
whole_w, ended_n, read_six, differ_n, lawful_tail = tally(), 0, 0, 0, 0
shown = 0
plain = [0, 0]
for name, prompt, written, reference in rows:
    question = prompt.split(NL)[-1]
    b = radix_of(name)
    opening = u.worked_next(question, b)
    if opening is None or not opening.startswith("\n"):
        plain[0] += written.startswith(reference + NL)  # a one-place question: the world's piece is its answer, and no chain stands
        plain[1] += 1
        continue
    lines, ended, ref = read_chain(question, written, reference, b)
    width = len(question.split(" ")[0]) if not name.startswith("rules:r") else f"radix {'seven (held)' if b == 7 else 'ten' if b == 10 else '3 to 6, 8, 9'}, width {len(question.split(' ')[0])}"
    whole = ended and len(lines) == len(ref) - 1 and all(l[4] for l in lines)
    whole_w[width][0] += whole
    whole_w[width][1] += 1
    ended_n += ended
    read_six += len(lines) >= 6
    slipped = [i for i, l in enumerate(lines) if l[3]]
    for kind, line, world, differs, at_ref in lines:
        by_kind[kind][0] += not differs
        by_kind[kind][1] += 1
        by_kind_ref[kind][0] += at_ref
        by_kind_ref[kind][1] += 1
        if kind in ("product", "sum") and "unread" not in differs:
            moves[0] += "moves" not in differs
            moves[1] += 1
            meeting[0] += "meeting" not in differs
            meeting[1] += 1
            if "meeting" in differs:
                r = u.read_record(line, "*" if kind == "product" else "+", b)
                true = r[0] * r[1] if kind == "product" else r[0] + r[1]
                d = r[2] - true
                meet_shape[(kind, ("last digit kept, off by ten" if b == 10 else "last digit kept, off by the radix") if abs(d) == b else "off by one" if abs(d) == 1 else "other")] += 1
        if kind == "state":
            for f in differs:
                fields[f] += 1
    if not whole and lines:
        differ_n += 1
        slips[min(len(slipped), 3)] += 1
        if slipped:
            k0 = slipped[0]
            first[(lines[k0][0], "+".join(lines[k0][3]))] += 1
            for l in lines[k0 + 1:]:
                below[0] += not l[3]
                below[1] += 1
                below_ref[0] += l[4]
                below_ref[1] += 1
            lawful_tail += all(not l[3] for l in lines[k0 + 1:])
    if shown < show and not whole and lines:
        shown += 1
        print(f"--- {name}  {question}")
        for kind, line, world, differs, at_ref in lines:
            mark = "follows from her lines" if not differs else "differs (" + ", ".join(differs) + f"); the world's step: {world}"
            print(f"  {line:<28} {mark}{'' if at_ref else '   [not the reference line]'}")


def show_tally(title, t, order=None):
    print(title)
    for key in order or sorted(t):
        if key in t:
            print(f"  {key}: {t[key][0]} of {t[key][1]}")


kinds = ("state", "product", "sum", "answer")
print(f"one-place questions (no chain): her answer agrees with the reference in {plain[0]} of {plain[1]}")
print(f"chains {len(rows) - plain[1]}; the world reads six lines or more in {read_six}; she writes the chain to its answer in {ended_n}")
show_tally("chains whole against the reference, by width", whole_w)
show_tally("her lines that are the world's step from her own lines above, by kind", by_kind, kinds)
show_tally("her lines that are the reference's line, by kind", by_kind_ref, kinds)
print(f"her records: the expression is the world's step in {moves[0]} of {moves[1]}; the answer is the world's answer to her own expression in {meeting[0]} of {meeting[1]}")
print("her records' answers that differ:", dict(meet_shape))
print("her states' fields that differ:", dict(fields))
print(f"chains that differ from the reference: {differ_n}; by their count of lines that differ from the world's step (3 is three or more): {dict(sorted(slips.items()))}")
print(f"chains whose every line below the first differing line follows from her own lines: {lawful_tail}")
print(f"lines below a chain's first differing line: the world's step from her own lines in {below[0]} of {below[1]}; the reference's line in {below_ref[0]} of {below_ref[1]}")
print("a chain's first differing line:", dict(sorted(first.items(), key=lambda kv: -kv[1])))
