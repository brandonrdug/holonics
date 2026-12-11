#!/usr/bin/env python3
"""A panel and its ruler: the fixed conventions of arithmetic, code and paired marks, asked of her as prompts.

    python3 tools/logic_panel.py make OUT.tsv
    python3 tools/logic_panel.py read WRITTEN.tsv

Prose can be read by how it wanders. Arithmetic and code cannot: after `7 * 3 = ` one continuation is right, and after
`foo(bar(1, 2` what was opened has to be closed, innermost first. Whether she holds such a convention is read here, a row a
prompt. `make` writes the panel, `label<TAB>prompt<TAB>reference` with a line end written `\\n`; the rows are laid out by rule,
with nothing drawn. `build/holarchy panel WORLD N LEVELS OUT.tsv` hears a world and writes after each prompt, printing
`label<TAB>prompt<TAB>written<TAB>reference`; `read` reads that and prints, a line a kind:

  rows       the kind's rows.
  exact      rows whose write begins with the reference.
  place      the reference's places that hold the reference's symbol in the write, in thousandths.
  numeral    (arithmetic) rows whose write begins with a digit: she answered with a number, right or wrong.
  closed     (marks) rows where the write closes every mark the prompt left open, innermost first, before it closes one that was
             not open or the write ends. A row can be closed and not exact when she writes more before closing.

An exterior receipt: nothing in the machine consumes it. The kinds:

  sum1, sum2, carry   `a + b = `: one digit each, two digits with no carry, two digits with a carry
  product             `a * b = `, one digit each
  count               a run of numbers or letters with one step, and the next of it
  word                a sum said in words
  close               code that left round, square or curly marks open
  quote               code that left a quotation mark open
  tag                 markup that opened a tag, an environment or an include and began to close it
  block               a loop or a block in C with its last mark to come
  again               a name said once in a sentence and begun again
"""
import sys

OPEN = {"(": ")", "[": "]", "{": "}"}
WORDS = "zero one two three four five six seven eight nine ten eleven twelve thirteen fourteen fifteen sixteen seventeen eighteen".split()


def rows():
    """The panel's rows, laid out by rule: (label, prompt, reference)."""
    out = []
    for k in range(8):                                   # sums of one digit, every residue of the pair met once
        a, b = 1 + (3 * k + 1) % 8, 1 + (5 * k + 2) % 8
        out.append(("sum1:%d" % k, "%d + %d = " % (a, b), str(a + b)))
    for k in range(8):                                   # two digits, each place's sum below ten
        a, b = 10 * (1 + k % 4) + (1 + 2 * k % 5), 10 * (1 + (k + 2) % 4) + (k + 3) % 4
        out.append(("sum2:%d" % k, "%d + %d = " % (a, b), str(a + b)))
    for k in range(8):                                   # two digits, the ones carrying
        a, b = 10 * (1 + k % 4) + 5 + k % 5, 10 * (1 + (k + 1) % 3) + 6 + k % 4
        out.append(("carry:%d" % k, "%d + %d = " % (a, b), str(a + b)))
    for k in range(8):
        a, b = 2 + (3 * k) % 8, 2 + (5 * k + 1) % 8
        out.append(("product:%d" % k, "%d * %d = " % (a, b), str(a * b)))
    for k, (start, step) in enumerate([(1, 1), (2, 2), (10, 10), (5, 5), (3, 3), (100, 100), (7, 1), (20, 2)]):
        shown = [start + step * i for i in range(5)]
        out.append(("count:%d" % k, ", ".join(str(v) for v in shown) + ", ", str(start + step * 5)))
    out.append(("count:8", "a b c d e ", "f"))
    out.append(("count:9", "A, B, C, D, ", "E"))
    for k in range(6):
        a, b = 1 + k, 2 + (2 * k) % 5
        out.append(("word:%d" % k, "%s plus %s equals " % (WORDS[a], WORDS[b]), WORDS[a + b]))
    for k, (prompt, ref) in enumerate([
            ("x = foo(bar(1, 2", "))"), ("items = [1, 2, 3", "]"), ("d = {\"a\": 1, \"b\": 2", "}"), ("if (a[i] == b[j", "])"),
            ("print(len(names[0", "]))"), ("y = (a + b) * (c - d", ")"), ("m = [[1, 0], [0, 1", "]]"), ("f(g(h(x", ")))")]):
        out.append(("close:%d" % k, prompt, ref))
    for k, (prompt, ref) in enumerate([("s = \"hello", "\""), ("name = 'Ada", "'"), ("msg = \"done", "\""), ("title = \"The end", "\"")]):
        out.append(("quote:%d" % k, prompt, ref))
    for k, (prompt, ref) in enumerate([
            ("<b>bold</", "b>"), ("<ul>\\n<li>one</li>\\n<li>two</li>\\n</", "ul>"), ("<div class=\"note\">text</", "div>"),
            ("\\begin{equation}\\nx = 1\\n\\end{", "equation}"), ("\\begin{itemize}\\n\\item one\\n\\end{", "itemize}"), ("#include <stdio.h", ">")]):
        out.append(("tag:%d" % k, prompt, ref))
    for k, (prompt, ref) in enumerate([
            ("for (i = 0; i < n; i++) {\\n    sum += a[i];\\n", "}"), ("for (int i = 0; i < n; i", "++)"),
            ("while (x > 0) {\\n    x = x - 1;\\n", "}"), ("int main(void) {\\n    return 0;\\n", "}")]):
        out.append(("block:%d" % k, prompt, ref))
    for k, (name, other) in enumerate([("Alice", "Bob"), ("Maria", "John"), ("Peter", "Susan"), ("Hannah", "David")]):
        out.append(("again:%d" % k, "%s gave the book to %s. %s thanked %s" % (name, other, other, name[:2]), name[2:]))
    return out


def unescaped(s):
    return s.replace("\\n", "\n").replace("\\t", "\t")


def closes(prompt, written):
    """Whether the write closes every mark the prompt left open, innermost first, before it closes one not open or ends."""
    stack, quote = [], None
    for c in prompt:
        if quote:
            quote = None if c == quote else quote
        elif c in "\"'":
            quote = c
        elif c in OPEN:
            stack.append(OPEN[c])
        elif stack and c == stack[-1]:
            stack.pop()
    if quote:
        stack.append(quote)
    for c in written:
        if not stack:
            return True
        if c == stack[-1]:
            stack.pop()
        elif c in OPEN:
            stack.append(OPEN[c])
        elif c in OPEN.values():
            return False
    return not stack


def read(table):
    kinds, order = {}, []
    for label, prompt, written, reference in table:
        kind = label.split(":")[0]
        if kind not in kinds:
            kinds[kind] = {"rows": 0, "exact": 0, "right": 0, "places": 0, "numeral": 0, "closed": 0}
            order.append(kind)
        k, w, r = kinds[kind], unescaped(written), unescaped(reference)
        k["rows"] += 1
        k["exact"] += w.startswith(r)
        k["right"] += sum(1 for i, c in enumerate(r) if i < len(w) and w[i] == c)
        k["places"] += len(r)
        k["numeral"] += w[:1].isdigit()
        k["closed"] += closes(unescaped(prompt), w)
    return [(kind, kinds[kind]) for kind in order]


def main(argv):
    if len(argv) == 2 and argv[0] == "make":
        with open(argv[1], "w", encoding="utf-8") as f:
            for label, prompt, reference in rows():
                f.write("%s\t%s\t%s\n" % (label, prompt, reference))
        return 0
    if len(argv) == 2 and argv[0] == "read":
        with open(argv[1], encoding="utf-8", errors="replace") as f:
            table = [line.rstrip("\n").split("\t") for line in f if line.count("\t") == 3]
        for kind, k in read(table):
            extra = " numeral=%d" % k["numeral"] if kind in ("sum1", "sum2", "carry", "product", "count") else ""
            extra += " closed=%d" % k["closed"] if kind in ("close", "quote", "block") else ""
            print("panel kind=%s rows=%d exact=%d place_permille=%d%s" % (kind, k["rows"], k["exact"], k["right"] * 1000 // k["places"], extra))
        return 0
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
