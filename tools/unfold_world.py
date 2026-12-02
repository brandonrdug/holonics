#!/usr/bin/env python3
"""The unfolding world's reference: an evaluation written as the chain of its own steps (the formal thread, December 2).

Usage:
  python3 tools/unfold_world.py "8393 * 3"            the product's record as the unfolded world writes it, with its lag census
  python3 tools/unfold_world.py "25179 / 3"           the quotient's record with its remainder (the same lines, written upward)
  python3 tools/unfold_world.py "774 + 399"           a sum's record (two strands under one head), and `"774 - 399"` a difference's
  python3 tools/unfold_world.py --radix 100 "8393 * 3"   the same class walked two places a step (a coarser chain)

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


def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("expression")
    p.add_argument("--radix", type=int, default=B)
    a = p.parse_args()
    words = a.expression.split()
    if len(words) != 3 or not (words[0].isdigit() and words[2].isdigit()) or words[1] not in "*/+-":
        raise SystemExit("an expression is `A * m`, `N / m`, `A + B` or `A - B`")
    x, op, y = int(words[0]), words[1], int(words[2])
    b = a.radix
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
