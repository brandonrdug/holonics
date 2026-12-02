#!/usr/bin/env python3
"""The unfolding world's reference: an evaluation written as the chain of its own steps (the formal thread, December 2).

Usage:
  python3 tools/unfold_world.py "8393 * 3"            the product's record as the unfolded world writes it, with its lag census
  python3 tools/unfold_world.py "25179 / 3"           the quotient's record with its remainder (the same lines, written upward)
  python3 tools/unfold_world.py "774 + 399"           a sum's record (two strands under one head), and `"774 - 399"` a difference's
  python3 tools/unfold_world.py --radix 100 "8393 * 3"   the same class walked two places a step (a coarser chain)
  python3 tools/unfold_world.py --worked "7583 * 5"      the product's worked chain: each step written as two plain records

The law (research/records/2026-12-02_AN_EVALUATION_UNFOLDS_AS_A_HEAD_WALKING_A_STRAND...). A value is a class and a line is a
representative of it. A step is one division with remainder, and the small state the head keeps between steps is the carry:

  product by m   state (X, c, D), class (X m + c) b^|D| + D;  X = b X' + d, t = d m + c  ->  (X', t div b, (t mod b) D)
  quotient by m  the same states read upward: t = b c' + e = d m + c with c < m, so the carry is the remainder
  sum            state (X, Y, c, D), class (X + Y + c) b^|D| + D;  t = x + y + c
  difference     state (X, Y, c, D), class (X - Y - c) b^|D| + D;  t = x - y - c + b [borrow]

Every step keeps the class (`cls`), the head's state stays under m (a finite head), and the chain ends when the operand is spent
and the carry is zero, never at a count. A coarser chain is the same law at radix b^k: the class does not name a radix.

The surface: a line is a state, `X * m + c D`. Its expression `X * m + c` is the answer's leading part, not yet evaluated, and
`D` after the space is the digits already settled (a product's) or not yet spent (a quotient's): `83 * 3 + 2 79` is 251 before 79.
A product's chain writes the states downward from its question, a quotient's the same states upward from its own, and each line's
two computed symbols are the two results of one division with remainder of three symbols on the line above:

  product   above `X'd * m + c D`,  below `X' * m + c' eD`   with d m + c = b c' + e   (a division by the radix)
  quotient  above `Q * m + r dD`,   below `Qq * m + r' D`    with b r + d = q m + r'   (a division by the multiplier)

  sum       above `X'x + Y'y + c D`,  below `X' + Y' + c' eD`  with x + y + c = b c' + e   (two strands, one head)
  difference above `X'x - Y'y - c D`, below `X' - Y' - c' eD`  with x - y - c = e - b c'   (the carry is the borrow)

The head stands at the template between the two numbers, so its three operands stand at held lags from what it writes, and
everything else on a line is the line above's symbol at the same column or the next one. Each of the head's operands is an edge of
its number: the digit before an operator or the digit after one, so a reader finds it by the template and never by a count. The
last step is written as the plain answer (`25179`, or `8393 r 0`), so an operand of one place is one step and its record is the
world's plain record. The quotient writes its digits so far as a word (`08`), which keeps its lines one length; a sum's and a
difference's lines shorten by a place while both strands last, and a spent strand stands as `0`. Every state line is an expression,
a space and the settled digits, and names `value(expression) b^|D| + D` (`line_class`). The surface is the lead's to fit to her
reader; the states are the law. `census` counts, for a chain, the places whose source is the place one line back.

The worked chain (`worked_chain`, a product's; the record §11). A step is two acts, a read and a table, and a table stands where
it was learned: the first arm's lines asked the head's two results at the head's place, and her one-place table, held at a plain
record's place, did not answer there (5 of 108 lines). So a worked chain writes each step as the plain records she already answers:

  7583 * 5 =          the question
  7583 * 5 + 0        a state, `D X * m + c`: the digits settled, then the leading part still an expression (none settled yet)
  3 * 5 = 15          the head's product, a plain record: its operands are the state's `x * m`, ten places back at every width
  15 + 0 = 15         the head's sum, a plain record: the product above, and the state's ` + c`, 16 or 18 places back
  5 758 * 5 + 1       the next state: the sum's last digit, the state above without its last digit, and the sum's tens

and so on to `915 7 * 5 + 2`, `7 * 5 = 35`, `35 + 2 = 37` and the answer `37915`. A state names `(X m + c) 10^|D| + D`
(`worked_class`). `worked_sources` names, for every place of a chain, where its symbol stands already and how far back.

A ruler and the world's reference, never the machine's: terrain at the exterior (CLAUDE.md, "No catered machinery": a terrain may
generate its truth with authored routines). Nothing here is read by a learner run.
"""
import argparse
import sys

B = 10


def digits(n, b=B):
    """The digits of n in radix b, the most significant first; zero is one digit."""
    out = []
    while True:
        out.append(n % b)
        n //= b
        if n == 0:
            return out[::-1]


def number(ds, b=B):
    v = 0
    for e in ds:
        v = v * b + e
    return v


def product_states(a, m, b=B, carry=0):
    """The head walking left: from (a, carry, ()) to (0, 0, D), one division by the radix a step."""
    X, c, D = a, carry, ()
    out = [(X, c, D)]
    while X > 0 or c > 0:
        t = (X % b) * m + c
        X, c, D = X // b, t // b, (t % b,) + D
        out.append((X, c, D))
    return out


def product_class(state, m, b=B):
    X, c, D = state
    return (X * m + c) * b ** len(D) + number(D, b)


def quotient_states(n, m, b=B):
    """The head walking right: from (0, 0, digits of n) to (Q, r, ()), one division by the divisor a step."""
    X, c, D = 0, 0, tuple(digits(n, b))
    out = [(X, c, D)]
    while D:
        t = c * b + D[0]
        X, c, D = X * b + t // m, t % m, D[1:]
        out.append((X, c, D))
    return out


def sum_states(x, y, b=B, sign=1):
    """Two strands under one head: a sum (sign 1) or a difference x - y with x >= y (sign -1); the carry is the borrow there."""
    X, Y, c, D = x, y, 0, ()
    out = [(X, Y, c, D)]
    while X > 0 or Y > 0 or c > 0:
        t = X % b + sign * (Y % b) + sign * c
        carry = (1 if t < 0 else 0) if sign < 0 else t // b
        X, Y, c, D = X // b, Y // b, carry, (t % b,) + D
        out.append((X, Y, c, D))
    return out


def sum_class(state, b=B, sign=1):
    X, Y, c, D = state
    return (X + sign * Y + sign * c) * b ** len(D) + number(D, b)


def fold_states(step, start, items):
    """A fold's unfolding is its scan: states (s, rest), class fold(step, s, rest)."""
    s, out = start, [(start, tuple(items))]
    for k, x in enumerate(items):
        s = step(s, x)
        out.append((s, tuple(items[k + 1:])))
    return out


def show(ds, b=B):
    width = len(str(b - 1))
    return "".join(str(e).zfill(width) for e in ds)


def state_line(X, m, c, D, b=B, places=0):
    """A state on its surface, `X * m + c D`: the answer's leading part still an expression, a space, and the digits settled (a
    product's) or not yet spent (a quotient's). `places` writes X as a word of that many digits (a quotient's digits so far)."""
    word = str(X) if b == B else show(digits(X, b), b)
    return f"{word.zfill(places * len(str(b - 1)))} * {m} + {c} {show(D, b)}"


def product_chain(a, m, b=B):
    """The product's chain on its surface: the states between the question and the answer, one a place of the operand after the
    first, and the answer. An operand of one place is one step, and its chain is the plain record."""
    states = product_states(a, m, b)
    return [state_line(X, m, c, D, b) for X, c, D in states[1:len(digits(a, b))]], str(a * m)


def quotient_chain(n, m, b=B):
    """The quotient's chain on its surface: the same states read upward, the quotient's digits so far as a word, and the answer
    with its remainder."""
    states = quotient_states(n, m, b)
    lines = [state_line(X, m, c, D, b, places=k) for k, (X, c, D) in enumerate(states[1:-1], start=1)]
    return lines, f"{n // m} r {n % m}"


def sum_chain(x, y, sign=1, b=B):
    """A sum's (sign 1) or a difference's (sign -1, x >= y) chain on its surface: the states `X + Y + c D` (`X - Y - c D`) while a
    strand holds more than one place, and the plain answer. Two operands of one place are one step, the plain record."""
    op = "+" if sign > 0 else "-"
    states = sum_states(x, y, b, sign)
    lines = [f"{X} {op} {Y} {op} {c} {show(D, b)}" for X, Y, c, D in states[1:max(len(digits(x, b)), len(digits(y, b)))]]
    return lines, str(x + sign * y)


def record(question, lines, answer):
    """The record as the unfolded world writes it: the question, and what follows its `= ` (a one-step chain is the plain record)."""
    return question, "".join("\n" + l for l in lines) + ("\n" if lines else "") + answer


def product_record(a, m, b=B):
    return record(f"{a} * {m} = ", *product_chain(a, m, b))


def quotient_record(n, m, b=B):
    return record(f"{n} / {m} = ", *quotient_chain(n, m, b))


def sum_record(x, y, sign=1, b=B):
    return record(f"{x} {'+' if sign > 0 else '-'} {y} = ", *sum_chain(x, y, sign, b))


def read_line(line):
    """A product's or a quotient's state line's fields (X, m, c, the digits after the space, the count of X's written places), or
    None where it is none."""
    try:
        left, right = line.split(" + ")
        X, m = left.split(" * ")
        c, D = right.split(" ")
        if not (X.isdigit() and m.isdigit() and c.isdigit() and D.isdigit()):
            return None
        return int(X), int(m), int(c), tuple(int(e) for e in D), len(X)
    except ValueError:
        return None


def read_strands(line):
    """A sum's or a difference's state line's fields (X, Y, c, the digits after the space, the sign), or None where it is none."""
    words = line.split(" ")
    if len(words) != 6 or words[1] != words[3] or words[1] not in "+-" or not all(w.isdigit() for w in words[0::2] + words[5:]):
        return None
    return int(words[0]), int(words[2]), int(words[4]), tuple(int(e) for e in words[5]), 1 if words[1] == "+" else -1


def line_class(line, b=B):
    """The class a written state line names: its expression's value over its digits, `value(expression) b^|D| + D`, with the
    expression `X m + c`, `X + Y + c` or `X - Y - c`."""
    fields = read_line(line)
    if fields is not None:
        X, m, c, D, _ = fields
        return (X * m + c) * b ** len(D) + number(D, b)
    fields = read_strands(line)
    if fields is not None:
        X, Y, c, D, sign = fields
        return (X + sign * Y + sign * c) * b ** len(D) + number(D, b)
    return None


def line_operator(line):
    """The operator and the second operand a state line carries (`*` and its multiplier, or a strand's sign alone)."""
    fields = read_line(line)
    if fields is not None:
        return "*", fields[1]
    fields = read_strands(line)
    return None if fields is None else ("+" if fields[4] > 0 else "-", None)


def lawful(x, op, m, written, b=B):
    """What the world reads in a written chain of `x * m`, `x / m`, `x + m` or `x - m`: (kept, fine, whole). `kept`: every line names
    the question's class (the product, the dividend, the sum or the difference) under the question's operator (and multiplier) and the
    last line is the answer, so a chain that skips lines is kept. `fine`: the lines are the finest chain's, one place a line. `whole`:
    the last line is the reference answer."""
    if not written:
        return False, False, False
    if op in "+-":
        reference, answer = sum_chain(x, m, 1 if op == "+" else -1, b)
        value, carried = x + m if op == "+" else x - m, (op, None)
    else:
        reference, answer = product_chain(x, m, b) if op == "*" else quotient_chain(x, m, b)
        value, carried = x * m if op == "*" else x, ("*", m)
    *lines, last = written
    whole = last == answer
    kept = whole and all(line_class(l, b) == value and line_operator(l) == carried for l in lines)
    return kept, whole and lines == reference, whole


def census(lines):
    """For a chain's lines after the first: the places that hold the symbol one line back at the same column (an operand's or a
    settled digit's), the places that hold the symbol one line back at the next column on either side (the template's slide), and
    the rest, the head's. A count of symbols, so a head's result that equals its neighbour above is counted with the held."""
    held = slid = total = 0
    for above, line in zip(lines, lines[1:]):
        for p, ch in enumerate(line):
            total += 1
            if p < len(above) and above[p] == ch:
                held += 1
            elif (p + 1 < len(above) and above[p + 1] == ch) or (0 < p <= len(above) and above[p - 1] == ch):
                slid += 1
    return {"places": total, "held": held, "slid": slid, "other": total - held - slid}

def worked_chain(a, m):
    """A product's worked chain (decimal): for each place of the operand a state line `D X * m + c` (the digits settled, newest
    first, a space, and the leading part still an expression; the first has no digit settled and is the question's expression with
    ` + 0`), the head's product as a plain record `x * m = p`, and the head's sum as a plain record `p + c = t`; then the answer.
    The next state is `eD X' * m + c'` with `t = 10 c' + e`. An operand of one place has no line: its record is the plain record."""
    lines = []
    if a < B:
        return lines, str(a * m)
    X, c, D = a, 0, ""
    while True:
        lines.append(f"{D + ' ' if D else ''}{X} * {m} + {c}")
        p = (X % B) * m
        t = p + c
        lines.append(f"{X % B} * {m} = {p}")
        lines.append(f"{p} + {c} = {t}")
        if X < B:
            return lines, str(a * m)
        X, c, D = X // B, t // B, str(t % B) + D


def worked_record(a, m):
    return record(f"{a} * {m} = ", *worked_chain(a, m))


def read_worked(line):
    """A worked chain's state line's fields (D as written, X, m, c), or None where it is none."""
    try:
        left, c = line.split(" + ")
        head, m = left.split(" * ")
    except ValueError:
        return None
    words = head.split(" ")
    if len(words) > 2 or not all(w.isdigit() for w in words + [m, c]):
        return None
    return (words[0] if len(words) == 2 else ""), int(words[-1]), int(m), int(c)


def worked_class(line):
    """The class a worked chain's state line names, `(X m + c) 10^|D| + D`, or None where it is no state line."""
    fields = read_worked(line)
    if fields is None:
        return None
    D, X, m, c = fields
    return (X * m + c) * B ** len(D) + (int(D) if D else 0)


def asks(text):
    """The places where a worked chain's text asks a plain record's answer: for each line that holds ` = ` with something after it,
    the (start, end) of what follows (a question whose chain runs below it asks nothing on its own line). A reading that gives her
    the chain and takes only these places reads her tables apart from every move."""
    out, at = [], 0
    for line in text.split("\n"):
        k = line.find(" = ")
        if 0 <= k < len(line) - 3:
            out.append((at + k + 3, at + len(line)))
        at += len(line) + 1
    return out


def worked_sources(a, m):
    """For a product's worked record, the text and, for each place after the question's line, where its symbol stands already:
    `(symbol, kind, lag)`. Kinds: `table` (a plain record's answer: the meeting, the head's), `near` (a symbol moved from at most
    18 places back, the same lag at every width and every step), `far` (a symbol moved by a lag that grows with the operand's
    width: from the state above, or from the question for the first state), `carry` (the sum's tens, or 0 where it has none: one
    symbol with a default, as far back as a state is long), `form` (` = `, a line's end, the first state's ` + 0`, and the space
    that opens between the first settled digit and the operand)."""
    question, rest = worked_record(a, m)
    lines, answer = worked_chain(a, m)
    out, at, above = [], len(question) + 1, None
    for k, line in enumerate(lines):
        if k % 3 == 0 and above is None:
            kinds = [("far", len(question) + 1)] * (len(line) - 4) + [("form", 0)] * 4
        elif k % 3 == 0:
            start, old = above
            lag = at - start + len(line) - len(old)
            first = not read_worked(old)[0]
            run = len(line) - 8
            kinds = [("near", 2)] + [("form", 0) if first and j == 1 else ("far", lag + 1) for j in range(1, run)]
            kinds += [("far", lag)] * 7 + [("carry", 0)]
        elif k % 3 == 1:
            kinds = [("near", 10)] * 5 + [("form", 0)] * 3 + [("table", 0)] * (len(line) - 8)
        else:
            p = line.index(" ")
            kinds = [("near", p + 1)] * p + [("near", 14 + 2 * p)] * 4 + [("form", 0)] * 3 + [("table", 0)] * (len(line) - p - 7)
        if k % 3 == 0:
            above = (at, line)
        out += [(line[j], kind, lag) for j, (kind, lag) in enumerate(kinds)] + [("\n", "form", 0)]
        at += len(line) + 1
    if lines:
        t = lines[-1].rsplit(" ", 1)[1]
        D = read_worked(lines[-3])[0]
        if answer == t + D:
            out += [(e, "near", len(t) + 1) for e in t] + [(e, "far", at + len(t) - above[0]) for e in D]
        else:
            out += [(e, "table", 0) for e in answer]
    else:
        out += [(e, "table", 0) for e in answer]
    return question + rest, out


def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("expression")
    p.add_argument("--radix", type=int, default=B)
    p.add_argument("--worked", action="store_true", help="a product's worked chain, with the count of its places by kind")
    a = p.parse_args()
    words = a.expression.split()
    if len(words) != 3 or not (words[0].isdigit() and words[2].isdigit()) or words[1] not in "*/+-":
        raise SystemExit("an expression is `A * m`, `N / m`, `A + B` or `A - B`")
    x, op, y = int(words[0]), words[1], int(words[2])
    b = a.radix
    if a.worked:
        if op != "*" or y >= B or b != B:
            raise SystemExit("a worked chain is a product's, `A * m` with m one digit, in decimal")
        text, sources = worked_sources(x, y)
        print(text)
        count = {}
        for _, kind, lag in sources:
            count.setdefault(kind, []).append(lag)
        far = sorted(set(count.get("far", [])))
        print(f"# places after the question's line {len(sources)}: " + ", ".join(f"{k} {len(v)}" for k, v in sorted(count.items()))
              + (f"; the far moves span {far[0]} to {far[-1]} places" if far else ""), file=sys.stderr)
        return
    if op == "/" and y == 0:
        raise SystemExit("no quotient by zero")
    if op == "-" and x < y:
        raise SystemExit("a difference is written larger first")
    if op in "*/":
        question, rest = product_record(x, y, b) if op == "*" else quotient_record(x, y, b)
        lines, _ = product_chain(x, y, b) if op == "*" else quotient_chain(x, y, b)
    else:
        sign = 1 if op == "+" else -1
        question, rest = sum_record(x, y, sign, b)
        lines, _ = sum_chain(x, y, sign, b)
    print(question + rest)
    if len(lines) > 1:
        c = census(lines)
        print(f"# lines {len(lines)}, of {len(lines[0])} to {len(lines[-1])} places; after the first: {c['places']} places, {c['held']} hold the"
              f" place one line back, {c['slid']} the place beside it, {c['other']} are the rest (the head's two results among them)", file=sys.stderr)


if __name__ == "__main__":
    main()
