#!/usr/bin/env python3
"""The unfolding world's reference: an evaluation written as the chain of its own steps (the formal thread, December 2).

Usage:
  python3 tools/unfold_world.py "8393 * 3"            the product's record as the unfolded world writes it, with its lag census
  python3 tools/unfold_world.py "25179 / 3"           the quotient's record with its remainder (the same lines, written upward)
  python3 tools/unfold_world.py "774 + 399"           a sum's record (two strands under one head), and `"774 - 399"` a difference's
  python3 tools/unfold_world.py --radix 100 "8393 * 3"   the same class walked two places a step (a coarser chain)
  python3 tools/unfold_world.py --worked "7583 * 5"      the product's worked chain: each step written as two plain records
  python3 tools/unfold_world.py --radix 7 --rules 1 "345 * 5"   the rules world: the same chain in radix seven under its table
  python3 tools/unfold_world.py --table 2                the table world: a table of letters drawn at the key, and expressions evaluated under it
  python3 tools/unfold_world.py --binary 3               the binary world (a draft): a product with a multiplier of several places, a sum or a
                                                         difference, in radix two, each worked as the product's chain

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

The table world (`table_record`; the record of December 3, "A table that stands in the passage is the whole law..."). The rules
world with its table set free of arithmetic: the values are letters named afresh at every key, the table is drawn (entry by entry,
or a ring), and a question is an expression of those values, a word or nested. One step replaces the first meeting, two values
with one sign between them, by the table's value for it, and the expression that results is written as a question, so what
follows any question is that question's own record:

  u | p | u & k = \n u | p = u \n u | u & k = \n u | u = k \n k & k = k     (line feeds written out)

A record's left side is five places moved together from the question above; its answer is the table's line; the next question is
the question above with the meeting replaced by its value, one run that slips four places where the value stands (eight where
the meeting's parentheses go with it). Every line names one value (`table_value`). A word under a table is a machine of finitely
many states run on its input, and under a ring a walk; a nested expression takes its operands before its operation.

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

def numeral(n, b=B):
    """A number as the worked world writes it in radix b: its digits, each one symbol (a radix of at most ten)."""
    return "".join(str(e) for e in digits(n, b))


def numeral_value(word, b=B):
    """The number a word of digits names in radix b, or None where it is empty or holds a symbol that is no digit of that radix."""
    if not word or not (word.isascii() and word.isdigit()) or any(int(ch) >= b for ch in word):
        return None
    return number([int(ch) for ch in word], b)


def worked_chain(a, m, b=B):
    """A product's worked chain: for each place of the operand a state line `D X * m + c` (the digits settled, newest
    first, a space, and the leading part still an expression; the first has no digit settled and is the question's expression with
    ` + 0`), the head's product as a plain record `x * m = p`, and the head's sum as a plain record `p + c = t`; then the answer.
    The next state is `eD X' * m + c'` with `t = b c' + e`. An operand of one place has no line: its record is the plain record.
    Every numeral is written in radix b (ten where none is given), and no line names the radix: the step is the same in every
    radix and only the records' answers differ (the record §13). The multiplier and the carry are numerals of the radix too, so
    a multiplier of several places (radix two's, whose one-place multipliers are 0 and 1) keeps the chain's form: the head's
    product is then a digit times the multiplier and its sum a sum of several places (the binary world, below)."""
    lines = []
    if a < b:
        return lines, numeral(a * m, b)
    X, c, D, M = a, 0, "", numeral(m, b)
    while True:
        lines.append(f"{D + ' ' if D else ''}{numeral(X, b)} * {M} + {numeral(c, b)}")
        p = (X % b) * m
        t = p + c
        lines.append(f"{X % b} * {M} = {numeral(p, b)}")
        lines.append(f"{numeral(p, b)} + {numeral(c, b)} = {numeral(t, b)}")
        if X < b:
            return lines, numeral(a * m, b)
        X, c, D = X // b, t // b, str(t % b) + D


def worked_record(a, m, b=B):
    return record(f"{numeral(a, b)} * {numeral(m, b)} = ", *worked_chain(a, m, b))


def read_worked(line, b=B):
    """A worked chain's state line's fields (D as written, X, m, c), or None where it is none (its numerals read in radix b)."""
    try:
        left, c = line.split(" + ")
        head, m = left.split(" * ")
    except ValueError:
        return None
    words = head.split(" ")
    if len(words) > 2:
        return None
    values = [numeral_value(w, b) for w in words + [m, c]]
    if any(v is None for v in values):
        return None
    return (words[0] if len(words) == 2 else ""), values[-3], values[-2], values[-1]


def worked_class(line, b=B):
    """The class a worked chain's state line names, `(X m + c) b^|D| + D`, or None where it is no state line."""
    fields = read_worked(line, b)
    if fields is None:
        return None
    D, X, m, c = fields
    return (X * m + c) * b ** len(D) + (numeral_value(D, b) if D else 0)


def read_record(line, op, b=B):
    """A plain record's fields (u, v, w) where the line is `u OP v = w` of digit words, w None where nothing follows its `= `
    (a record the world has not answered yet), or None where it is no such line (its numerals read in radix b)."""
    left, eq, w = line.partition(" = ")
    if not eq:
        return None
    words = left.split(" ")
    if len(words) != 3 or words[1] != op:
        return None
    u, v = numeral_value(words[0], b), numeral_value(words[2], b)
    if u is None or v is None or not (w == "" or numeral_value(w, b) is not None):
        return None
    return u, v, (numeral_value(w, b) if w else None)


def worked_next(text, b=B):
    """The world's step from a chain as it stands (the record §11.9): what the worked world appends to `text`, a question
    `A * m = ` and whatever lines stand under it, or None where it reads no chain there or the chain has ended. The world reads
    only the last state line and the lines below it, as they are written, and never the question above them: a state, then the
    head's product record `x * m = p` (x the state's last operand digit); a product record `u * v = w`, then the sum record
    `w + c = t` with the state's carry c and w as written; a sum record `u + v = t`, then the next state `eD X' * m + c'` with
    t = b c' + e as written, or the answer, the number `tD` names, where the operand is spent. Under a question with no line below it the world
    writes the first state, or the plain answer where the operand has one place. Each piece opens with the line feed that starts
    its line, so the pieces from a bare question, joined, are `worked_record`'s text. A record that ends at its `= ` is answered
    on its own line (the piece is the answer alone). Every numeral is read and written in radix b."""
    lines = text.split("\n")
    states = [k for k, l in enumerate(lines) if read_worked(l, b) is not None]
    if not states:
        q = lines[0]
        if len(lines) != 1 or not q.endswith(" = "):
            return None
        r = read_record(q, "*", b)
        if r is None or r[1] >= b or r[2] is not None or numeral(r[0], b) + " * " + numeral(r[1], b) + " = " != q:
            return None
        return numeral(r[0] * r[1], b) if r[0] < b else f"\n{numeral(r[0], b)} * {r[1]} + 0"
    D, X, m, c = read_worked(lines[states[-1]], b)
    tail = lines[states[-1] + 1:]
    if not tail:
        return f"\n{X % b} * {numeral(m, b)} = {numeral(X % b * m, b)}"
    product = read_record(tail[0], "*", b)
    if product is None:
        return None
    if len(tail) == 1:
        if product[2] is None:
            return numeral(product[0] * product[1], b)
        return f"\n{numeral(product[2], b)} + {numeral(c, b)} = {numeral(product[2] + c, b)}"
    total = read_record(tail[1], "+", b)
    if total is None or product[2] is None or len(tail) > 2:
        return None
    if total[2] is None:
        return numeral(total[0] + total[1], b)
    t = total[2]
    if X < b:
        return f"\n{numeral(t * b ** len(D) + (numeral_value(D, b) if D else 0), b)}"
    return f"\n{t % b}{D} {numeral(X // b, b)} * {numeral(m, b)} + {numeral(t // b, b)}"


def rules_keys(a, m, b=B):
    """The records a product's chain in radix b writes, each once, in the chain's order: each head's product and each sum (for
    an operand of one place, the question's own record)."""
    lines, answer = worked_chain(a, m, b)
    if not lines:
        return [f"{numeral(a, b)} * {m} = {answer}"]
    out = []
    for line in lines:
        if " = " in line and line not in out:
            out.append(line)
    return out


MASK = (1 << 64) - 1
RULES_OTHERS, RULES_ORDER, RULES_DRAW, RULES_HELD_RADIX = 0x6F74686572730A01, 0x6F726465720A0A02, 0x72756C65730A0A03, 7


def fnv(octets):
    """FNV-1a over octets, the world's (`athena::world::fnv`)."""
    h = 0xCBF29CE484222325
    for o in octets:
        h = ((h ^ o) * 0x100000001B3) & MASK
    return h


def mix(z):
    """The world's mixer (`athena::world::mix`)."""
    z = (z + 0x9E3779B97F4A7C15) & MASK
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
    return z ^ (z >> 31)


def held(expression):
    """A held expression, one in sixteen by its own octets' key (`athena::world::held`): never written into a section."""
    return mix(fnv(expression.encode())) % 16 == 0


def rules_menu(a, m, b, key, others=None):
    """The table that stands above a rules question (the record §13): the records the chain will write (`rules_keys`), among
    `others` records of the same radix whose expressions it will not write (as many as it writes, where none is given). The
    others are the pool's lines of least rank under `key`, and the table's order is its lines' rank under `key` and a second
    salt (a line's rank is the world's mixer over the key and the line's octets, so the table is the same wherever it is drawn).
    Every line is a true record of radix b, and no two lines share an expression, so each expression the chain writes is
    answered by one line above it."""
    need = rules_keys(a, m, b)
    left = {line.split(" = ")[0] for line in need}
    pool = {f"{x} * {k} = {numeral(x * k, b)}" for x in range(b) for k in range(2, b)}
    pool |= {f"{numeral(x * k, b)} + {c} = {numeral(x * k + c, b)}" for x in range(b) for k in range(2, b) for c in range(b - 1)}
    rank = lambda salt: lambda line: (mix(key ^ salt ^ fnv(line.encode())), line)
    pool = sorted((line for line in pool if line.split(" = ")[0] not in left), key=rank(RULES_OTHERS))
    return sorted(need + pool[:len(need) if others is None else others], key=rank(RULES_ORDER))


def rules_passage(a, m, b, key, others=None):
    """A rules record (the record §13): the table (`rules_menu`), a line a record, then the question `A * m = ` and what the
    worked world writes after it, every numeral in radix b. Returns the passage up to the question's `= ` and what follows it.
    The radix is named nowhere: it is what the table above the question says, and each record line of the chain stands, whole,
    as a line of that table."""
    question, rest = worked_record(a, m, b)
    return "".join(line + "\n" for line in rules_menu(a, m, b, key, others)) + question, rest


def rules_draw(key, keep_held=False):
    """The rules world's draw at `key`: `(a, m, b)`, a radix of 3 to 10, a multiplier of 2 to b - 1 and an operand of one to
    five places in that radix. A draw whose radix is the held radix (seven) or whose expression is held (`held`, its numerals
    as written) is never written into a section and is drawn again from its stream; with `keep_held` the draw kept is the
    first that is held in either way (a panel's)."""
    z = mix(key ^ RULES_DRAW)
    while True:
        def draw(n):
            nonlocal z
            z = mix(z)
            return z % n
        b = 3 + draw(8)
        m = 2 + draw(b - 2)
        width = 1 + draw(5)
        low = 0 if width == 1 else b ** (width - 1)
        a = low + draw(b ** width - low)
        if (b == RULES_HELD_RADIX or held(f"{numeral(a, b)} * {m}")) == keep_held:
            return a, m, b


def rules_record(key, keep_held=False):
    """The rules world's record at `key`: its draw's passage up to the question's `= ` and what follows it, and the radix."""
    a, m, b = rules_draw(key, keep_held)
    return rules_passage(a, m, b, key) + (b,)


RULES_PANEL = 0x70616E656C0A0A04


def rules_panel(n=4):
    """The rules world's held panels (the record §13), as rows of `name<TAB>prompt<TAB>reference` with a line feed written
    as backslash n. For each radix of 3 to 10 and each width of one to five places, up to `n` products no section writes
    (twice as many in the held radix): any product in the held radix, a held expression in the others (where a radix holds
    few products at a width its held ones are taken in the order of their keys, and a radix with none at a width has no row
    there). The first list holds a row a product, `rules:rB-wW:hN`, its table and question as the prompt and its chain as
    the reference. The second holds a row a place where the chain asks a plain record's answer, `rules:rB-wW:hN:aK` (a
    one-place product's own answer is its row `a0`): the text before it as the prompt and the answer as the reference, so
    a write of a few places reads whether her answer is the table's above her. A ruler's rows: no section writes one."""
    esc = lambda t: t.replace("\n", "\\n")
    rows, ask_rows = [], []
    for b in range(3, 11):
        for width in range(1, 6):
            low = 0 if width == 1 else b ** (width - 1)
            count = 2 * n if b == RULES_HELD_RADIX else n
            is_held = lambda a, m: b == RULES_HELD_RADIX or held(f"{numeral(a, b)} * {m}")
            if (b - 2) * (b ** width - low) <= 4096:
                products = [(a, m) for m in range(2, b) for a in range(low, b ** width) if is_held(a, m)]
                products = sorted(products, key=lambda am: mix(RULES_PANEL ^ (b << 48) ^ (am[0] << 8) ^ am[1]))[:count]
            else:
                products, z = [], mix(RULES_PANEL ^ (b << 48) ^ (width << 40))
                while len(products) < count:
                    z = mix(z)
                    m = 2 + z % (b - 2)
                    z = mix(z)
                    a = low + z % (b ** width - low)
                    if is_held(a, m) and (a, m) not in products:
                        products.append((a, m))
            for k, (a, m) in enumerate(products):
                name = f"rules:r{b}-w{width}:h{k}"
                question, rest = rules_passage(a, m, b, mix(RULES_PANEL ^ fnv(name.encode())))
                rows.append(f"{name}\t{esc(question)}\t{esc(rest)}")
                whole = question + rest
                places = [r for r in asks(whole) if r[0] > len(question)] or [(len(question), len(whole))]
                for j, (start, end) in enumerate(places):
                    ask_rows.append(f"{name}:a{j}\t{esc(whole[:start])}\t{esc(whole[start:end])}")
    return rows, ask_rows


BINARY_DRAW, BINARY_PANEL = 0x62696E6172790A05, 0x62696E70616E0A06


def worked_sum_chain(x, y, sign=1, b=B):
    """A sum's (sign 1) or a difference's (sign -1, x >= y) worked chain, in the product's form: for each place of the longer
    operand a state line `D X + Y + c` (`D X - Y - c`: the settled digits, a space, and what is left still an expression, the
    first with ` + 0`), then the head's two plain records, and the answer. A sum's records are the head's digits' sum `u + v = s`
    and the carry's `s + c = t`, the next state carrying `t = b c' + e`. A difference's are what the head takes, `v + c = w`, and
    the take from the head's digit, `u - w = t` where `u >= w`, else from the digit with a place borrowed, `u' - w = t` with
    `u' = u + b` written as its numeral and the next carry 1. Two operands of one place have no line: the record is the plain
    record. Every numeral is in radix b. Why: the step is the product's (a state, a meeting, a carry) with the multiplier's
    product replaced by the second strand's digit, so a section of sums and differences trains the chain's moves on the records
    a binary product's chain asks (its head's sums of several places), and the answer's residue is the operands' (the record of
    December 3, the binary diet)."""
    op = "+" if sign > 0 else "-"
    lines = []
    if x < b and y < b:
        return lines, numeral(x + sign * y, b)
    X, Y, c, D = x, y, 0, ""
    while True:
        lines.append(f"{D + ' ' if D else ''}{numeral(X, b)} {op} {numeral(Y, b)} {op} {numeral(c, b)}")
        u, v = X % b, Y % b
        if sign > 0:
            s, t = u + v, u + v + c
            lines.append(f"{u} + {v} = {numeral(s, b)}")
            lines.append(f"{numeral(s, b)} + {c} = {numeral(t, b)}")
            e, c = t % b, t // b
        else:
            w = v + c
            borrow = 1 if u < w else 0
            t = u + borrow * b - w
            lines.append(f"{v} + {c} = {numeral(w, b)}")
            lines.append(f"{numeral(u + borrow * b, b)} - {numeral(w, b)} = {t}")
            e, c = t, borrow
        if X < b and Y < b:
            return lines, numeral(x + sign * y, b)
        X, Y, D = X // b, Y // b, str(e) + D


def worked_sum_record(x, y, sign=1, b=B):
    return record(f"{numeral(x, b)} {'+' if sign > 0 else '-'} {numeral(y, b)} = ", *worked_sum_chain(x, y, sign, b))


def binary_expression(op, x, y):
    return f"{numeral(x, 2)} {op} {numeral(y, 2)}"


def binary_draw(key, keep_held=False, kind=None):
    """The binary world's draw at `key` (the lead's draft of December 3, for the next arm's diet): `(op, x, y)`, a product
    `A * m` (A of one to eight places, m of two or three, so its head's sums are of several places), a sum or a difference
    (x >= y) of operands of one to eight places, every numeral in radix two; `op` drawn from the key's stream, or `kind`'s where
    it is given (a region's kind: the draw is taken all the same). A held expression (`held`, as written) is never written into a
    section and is drawn again from its stream; with `keep_held` the draw kept is the first that is held. `athena::world::binary_draw`
    draws the same, draw for draw."""
    z = mix(key ^ BINARY_DRAW)
    while True:
        def draw(n):
            nonlocal z
            z = mix(z)
            return z % n
        op = "*+-"[draw(3)]
        op = kind or op
        width = lambda w: (0 if w == 1 else 2 ** (w - 1)) + draw(2 ** w - (0 if w == 1 else 2 ** (w - 1)))
        if op == "*":
            x, y = width(1 + draw(8)), width(2 + draw(2))
        else:
            x, y = width(1 + draw(8)), width(1 + draw(8))
            if op == "-" and x < y:
                x, y = y, x
        if held(binary_expression(op, x, y)) == keep_held:
            return op, x, y


def binary_record(key, keep_held=False, kind=None):
    """The binary world's record at `key`: the question `X op Y = ` and what the worked world writes after it, in radix two."""
    op, x, y = binary_draw(key, keep_held, kind)
    return worked_record(x, y, 2) if op == "*" else worked_sum_record(x, y, 1 if op == "+" else -1, 2)


def binary_panel(n=8):
    """The binary world's held panel, as rows of `name<TAB>prompt<TAB>reference` with a line feed written as backslash n: for each
    kind (product, sum, difference) and each width of the first operand of one to eight places, up to `n` held expressions in the
    order of their keys, `binary:K-wW:hN`. A ruler's rows: no section writes one."""
    esc = lambda t: t.replace("\n", "\\n")
    rows = []
    for op, kind in (("*", "product"), ("+", "sum"), ("-", "difference")):
        for w in range(1, 9):
            found, z = [], mix(BINARY_PANEL ^ (ord(op) << 48) ^ (w << 40))
            for _ in range(1 << 16):
                if len(found) == n:
                    break
                z = mix(z)
                x = (0 if w == 1 else 2 ** (w - 1)) + z % (2 ** w - (0 if w == 1 else 2 ** (w - 1)))
                z = mix(z)
                y = 2 + z % 6 if op == "*" else z % (2 ** 8)
                if op == "-" and y > x:
                    y = z % (x + 1)
                if held(binary_expression(op, x, y)) and (x, y) not in found:
                    found.append((x, y))
            for k, (x, y) in enumerate(found):
                question, rest = worked_record(x, y, 2) if op == "*" else worked_sum_record(x, y, 1 if op == "+" else -1, 2)
                rows.append(f"binary:{kind}-w{w}:h{k}\t{esc(question)}\t{esc(rest)}")
    return rows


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


TABLE_DRAW, TABLE_ORDER, TABLE_HELD, TABLE_PANEL = 0x7461626C650A0A05, 0x7461626C650A0A06, 0x7461626C650A0A07, 0x7461626C650A0A08
TABLE_SIGNS = "*+&|"
TABLE_ALPHABET = "abcdefghijklmnopqrstuvwxyz"
# The six letters no section of the table world writes: the letters of least rank under the world's mixer and a salt.
TABLE_HELD_LETTERS = "".join(sorted(sorted(TABLE_ALPHABET, key=lambda ch: mix(TABLE_HELD ^ ord(ch)))[:6]))
TABLE_LETTERS = "".join(ch for ch in TABLE_ALPHABET if ch not in TABLE_HELD_LETTERS)


def table_show(e):
    """An expression as the table world writes it: a value is one letter, and `(l, sign, r)` is `l sign r`, the right side in
    spaced parentheses where it is itself an expression. The left side is never in parentheses: `a * b * c` is `(a * b) * c`."""
    if isinstance(e, str):
        return e
    l, s, r = e
    return f"{table_show(l)} {s} {r if isinstance(r, str) else '( ' + table_show(r) + ' )'}"


def table_read(text):
    """The tree of an expression as the table world writes it (`table_show`'s inverse), or None where `text` is none."""
    tokens, at = text.split(" "), 0
    value = lambda t: len(t) == 1 and t in TABLE_ALPHABET

    def expression():
        nonlocal at
        if at >= len(tokens) or not value(tokens[at]):
            return None
        e, at = tokens[at], at + 1
        while at + 1 < len(tokens) and len(tokens[at]) == 1 and tokens[at] in TABLE_SIGNS:
            s, at = tokens[at], at + 1
            if tokens[at] == "(":
                at += 1
                r = expression()
                if r is None or isinstance(r, str) or at >= len(tokens) or tokens[at] != ")":
                    return None
                at += 1
            elif value(tokens[at]):
                r, at = tokens[at], at + 1
            else:
                return None
            e = (e, s, r)
        return e

    e = expression()
    return e if e is not None and at == len(tokens) else None


def table_leaves(e):
    return 1 if isinstance(e, str) else table_leaves(e[0]) + table_leaves(e[2])


def table_meeting(e):
    """The first meeting of an expression of two values or more: `(x, sign, y, at, alone)`, the first place from the left where
    two values stand with one sign between them, its offset in the written line, and whether it stands alone in its parentheses
    (which then go with it). It is the step a left-to-right evaluation takes first: an operation's operands are values before
    it applies, the left one first."""
    l, s, r = e
    if not isinstance(l, str):
        return table_meeting(l)
    if isinstance(r, str):
        return l, s, r, 0, False
    x, t, y, at, alone = table_meeting(r)
    return x, t, y, at + 6, alone or table_leaves(r) == 2


def table_put(e, v):
    """The expression with its first meeting replaced by the value `v`."""
    l, s, r = e
    if not isinstance(l, str):
        return (table_put(l, v), s, r)
    return v if isinstance(r, str) else (l, s, table_put(r, v))


def table_value(e, table):
    """The value an expression names under a table, a map from `(x, sign, y)` to a value, or None where a meeting has no line."""
    if isinstance(e, str):
        return e
    x, y = table_value(e[0], table), table_value(e[2], table)
    return table.get((x, e[1], y))


def table_chain(e, table):
    """An expression's chain under a table (the record of December 3): while more than two values stand, the first meeting as a
    plain record `x sign y = v`, the table's line for it, and the expression with the meeting replaced by `v`, written as a
    question (`... = `); the last question, of two values, is answered on its own line. Returns the lines after the question and
    the answer. Every line names one value (`table_value`), and what follows a question is that question's own record: a state
    is a question."""
    lines = []
    while table_leaves(e) > 2:
        x, s, y, _, _ = table_meeting(e)
        v = table[(x, s, y)]
        e = table_put(e, v)
        lines += [f"{x} {s} {y} = {v}", table_show(e) + " = "]
    return lines, table[e]


def table_draw(key, keep_held=False, letters=None):
    """The table world's draw at `key`: `(table, expressions)`. Two to four values, each a letter; one or two signs of
    `TABLE_SIGNS`; for each sign a whole table over the values, half the draws a table drawn entry by entry and half a cycle
    (the values in a ring under the names drawn, the first its identity); and one to three expressions under that one table,
    each of two to six values, half the draws a word (`a * b * c`, the left side always the longer) and half split at a drawn
    place at every level. The names are drawn afresh at every key, so no record's answer stands anywhere but in the table
    above it. A draw whose passage is held (`held`: the table, the earlier expressions' records and the last expression, as
    written) is never written into a section and is drawn again from its stream; with `keep_held` the draw kept is the first
    that is held. A section's values are of `TABLE_LETTERS`; with `letters` the values are drawn from those letters and the
    first draw is kept (a panel's, of `TABLE_HELD_LETTERS`)."""
    z = mix(key ^ TABLE_DRAW)

    def draw(n):
        nonlocal z
        z = mix(z)
        return z % n

    def pick(pool, n):
        pool = list(pool)
        for i in range(n):
            j = i + draw(len(pool) - i)
            pool[i], pool[j] = pool[j], pool[i]
        return pool[:n]

    while True:
        n, count, asked = 2 + draw(3), 1 + draw(2), 1 + draw(3)
        names = pick(TABLE_LETTERS if letters is None else letters, n)
        signs = pick(TABLE_SIGNS, count)
        table = {}
        for s in signs:
            cycle = draw(2) == 1
            for x in range(n):
                for y in range(n):
                    table[(names[x], s, names[y])] = names[(x + y) % n if cycle else draw(n)]

        def tree(k, word):
            if k == 1:
                return names[draw(n)]
            left = tree(k - 1 if word else 1 + draw(k - 1), word)
            s = signs[draw(count)]
            return (left, s, tree(k - table_leaves(left), word))

        expressions = []
        for _ in range(asked):
            leaves, word = 2 + draw(5), draw(2) == 0
            expressions.append(tree(leaves, word))
        if letters is not None or held(table_passage(table, expressions, key)[0][:-3]) == keep_held:
            return table, expressions


def table_menu(table, key):
    """A table as it stands above its questions: a line a meeting, `x sign y = v`, every meeting of every sign once, in the
    order of the lines' rank under `key` (the world's mixer over the key, a salt and the line's octets)."""
    return sorted((f"{x} {s} {y} = {v}" for (x, s, y), v in table.items()), key=lambda line: (mix(key ^ TABLE_ORDER ^ fnv(line.encode())), line))


def table_answered(e, table):
    """An expression's record under a table: the question `E = ` and what follows it. A chain's lines are not joined to the
    answer by a line feed: the answer stands on the last question's own line."""
    lines, answer = table_chain(e, table)
    return table_show(e) + " = ", "".join("\n" + l for l in lines) + answer


def table_passage(table, expressions, key):
    """A table record: the table (`table_menu`), each expression but the last with its whole record, a line feed after each,
    then the last expression's question and its chain. Returns the passage up to the last question's `= ` and what follows
    it. The earlier records are worked under the same table, so the table is paid once and read again."""
    passage = "".join(line + "\n" for line in table_menu(table, key))
    passage += "".join("".join(table_answered(e, table)) + "\n" for e in expressions[:-1])
    question, rest = table_answered(expressions[-1], table)
    return passage + question, rest


def table_record(key, keep_held=False, letters=None):
    """The table world's record at `key`: its draw's passage up to the last question's `= ` and what follows it."""
    return table_passage(*table_draw(key, keep_held, letters), key)


def table_line(line):
    """A plain record's fields `(x, sign, y, v)` where the line is `x sign y = v` of values, v None where nothing follows its
    `= `, or None where it is no such line."""
    left, eq, v = line.partition(" = ")
    e = table_read(left)
    if not eq or e is None or table_leaves(e) != 2 or not (v == "" or (len(v) == 1 and v in TABLE_ALPHABET)):
        return None
    return e + (v or None,)


def table_next(text):
    """The world's step from a table record as it stands: what the table world appends to `text`, or None where it reads no chain
    there or the chain has ended. The table is the passage's own: the answered records that open `text`, a line each, down to
    the first line that is none (the first to give a meeting holds where two disagree). The world then reads the last line and,
    under an answered record, the question above it, as they are written. A question of two values that ends at its `= `, or
    a record that does, is answered by the table (the piece is the answer alone). A question of more gets a line feed and its
    first meeting's record. An answered record under a question of more than two values gets a line feed and the question
    with its first meeting replaced by the record's answer as written, as a question. The pieces from a bare question, joined,
    are `table_passage`'s text. Nothing is handed to the step but the text: the rules it steps by are the lines she was given."""
    lines = text.split("\n")
    table, k = {}, 0
    while k < len(lines) and (r := table_line(lines[k])) is not None and r[3] is not None:
        table.setdefault(r[:3], r[3])
        k += 1
    chain = lines[k:]
    if not chain:
        return None
    question = lambda line: table_read(line[:-3]) if line.endswith(" = ") else None
    e = question(chain[-1])
    if e is not None and not isinstance(e, str):
        x, s, y, _, _ = table_meeting(e)
        v = table.get((x, s, y))
        return None if v is None else v if table_leaves(e) == 2 else f"\n{x} {s} {y} = {v}"
    r = table_line(chain[-1])
    above = question(chain[-2]) if len(chain) > 1 else None
    if r is None or r[3] is None or above is None or table_leaves(above) < 3:
        return None
    return "\n" + table_show(table_put(above, r[3])) + " = "


def table_sources(question, e, table):
    """For a table record, where each place after the question's `= ` has its symbol from: `(symbol, kind, lag)`. Kinds: `meeting`
    (a record's left side: five places moved together from the question above it, where its first meeting stands), `table` (a
    record's answer, and the answer of the last question: the table's line with that left side), `held` (a question's places
    before its meeting's value: the question above it, the same column), `value` (the record's answer, moved into the
    meeting's place), `slid` (a question's places after the value: the question above it, four places further on, or eight
    where the meeting's parentheses went with it; the line feed after a question that is not the last is the same run's), and
    `form` (a record's ` = ` and the line feed before each line). A question is the question above it with one meeting replaced
    by its value: one run that slips by what the meeting's value saved."""
    out, at, above, run = [], len(question), len(question) - len(table_show(e)) - 3, None
    while table_leaves(e) > 2:
        x, s, y, m, alone = table_meeting(e)
        v = table[(x, s, y)]
        out.append(("\n", "form", 0) if run is None else ("\n", "slid", run))
        record, start, saved, e = at + 1, at + 11, 8 if alone else 4, table_put(e, v)
        out += [(ch, "meeting", record - above - m) for ch in f"{x} {s} {y}"] + [(ch, "form", 0) for ch in " = "] + [(v, "table", 0), ("\n", "form", 0)]
        line, mv, run = table_show(e) + " = ", m - 2 if alone else m, start - above - saved
        out += [(ch, "held", start - above) for ch in line[:mv]] + [(v, "value", start + mv - (record + 8))] + [(ch, "slid", run) for ch in line[mv + 1:]]
        at, above = start + len(line), start
    return out + [(table[e], "table", 0)]


def table_panel(n=3):
    """The table world's held panels, as rows of `name<TAB>prompt<TAB>reference` with a line feed written as backslash n. For
    each shape of the last question (a word of two to six values, a nested expression of three to six), `n` records no
    section writes: held passages with a section's letters (`table:word-L4:h0`), and records whose values are the held
    letters (`table:letters-nested-L5:h0`). The first list holds a row a record, its table, its earlier records and its
    question as the prompt and its chain as the reference. The second holds a row a place where the chain asks the table,
    `...:aK` (each record's answer and the last question's): the text before it as the prompt and the answer as the
    reference, so a write of one place reads whether her answer is the line's above her. A ruler's rows: no section writes one."""
    esc = lambda t: t.replace("\n", "\\n")
    rows, ask_rows = [], []
    for tag, letters in (("", None), ("letters-", TABLE_HELD_LETTERS)):
        for shape in ("word", "nested"):
            for leaves in range(2 if shape == "word" else 3, 7):
                cls, found, j = f"table:{tag}{shape}-L{leaves}", 0, 0
                while found < n:
                    key = mix(TABLE_PANEL ^ fnv(f"{cls}:{j}".encode()))
                    j += 1
                    table, expressions = table_draw(key, True, letters)
                    last = expressions[-1]
                    if table_leaves(last) != leaves or ("(" in table_show(last)) != (shape == "nested"):
                        continue
                    name, found = f"{cls}:h{found}", found + 1
                    question, rest = table_passage(table, expressions, key)
                    rows.append(f"{name}\t{esc(question)}\t{esc(rest)}")
                    whole = question + rest
                    for k, (start, end) in enumerate(r for r in asks(whole) if r[0] >= len(question)):
                        ask_rows.append(f"{name}:a{k}\t{esc(whole[:start])}\t{esc(whole[start:end])}")
    return rows, ask_rows


def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("expression", nargs="?")
    p.add_argument("--radix", type=int, default=B)
    p.add_argument("--worked", action="store_true", help="a product's worked chain, with the count of its places by kind")
    p.add_argument("--rules", type=int, metavar="KEY", help="the rules world's passage for the product in --radix: the table drawn at KEY, the question and its worked chain")
    p.add_argument("--rules-panel", nargs=2, metavar=("OUT", "ASKS"), help="write the rules world's held panels: a row a held product, and a row a place that asks a record's answer")
    p.add_argument("--table", type=int, metavar="KEY", help="the table world's record at KEY: a table of letters, its questions and their chains, with the count of the last chain's places by kind")
    p.add_argument("--table-panel", nargs=2, metavar=("OUT", "ASKS"), help="write the table world's held panels: a row a held record, and a row a place that asks the table")
    p.add_argument("--binary", type=int, metavar="KEY", help="the binary world's record at KEY: a product, a sum or a difference in radix two and its worked chain")
    p.add_argument("--binary-panel", metavar="OUT", help="write the binary world's held panel")
    a = p.parse_args()
    if a.binary_panel:
        rows = binary_panel()
        with open(a.binary_panel, "x") as f:
            f.write("".join(row + "\n" for row in rows))
        print(f"{a.binary_panel}: {len(rows)} rows")
        return
    if a.binary is not None:
        question, rest = binary_record(a.binary)
        print(question + rest)
        return
    if a.rules_panel or a.table_panel:
        for path, rows in zip(a.rules_panel or a.table_panel, rules_panel() if a.rules_panel else table_panel()):
            with open(path, "x") as f:
                f.write("".join(row + "\n" for row in rows))
            print(f"{path}: {len(rows)} rows")
        return
    if a.table is not None:
        table, expressions = table_draw(a.table)
        question, rest = table_passage(table, expressions, a.table)
        print(question + rest)
        count = {}
        for _, kind, _ in table_sources(question, expressions[-1], table):
            count[kind] = count.get(kind, 0) + 1
        print(f"# places after the last question's `= ` {len(rest)}: " + ", ".join(f"{k} {v}" for k, v in sorted(count.items())), file=sys.stderr)
        return
    if a.expression is None:
        raise SystemExit("an expression is `A * m`, `N / m`, `A + B` or `A - B`")
    words = a.expression.split()
    if len(words) != 3 or not (words[0].isdigit() and words[2].isdigit()) or words[1] not in "*/+-":
        raise SystemExit("an expression is `A * m`, `N / m`, `A + B` or `A - B`")
    x, op, y = int(words[0]), words[1], int(words[2])
    b = a.radix
    if a.rules is not None or (a.worked and b != B):
        if op != "*" or not 3 <= b <= 10 or (x := numeral_value(words[0], b)) is None or not 2 <= y < b:
            raise SystemExit("a rules record is a product's, `A * m` written in a radix of 3 to 10 (`--radix`), m a digit of it from 2")
        question, rest = rules_passage(x, y, b, a.rules) if a.rules is not None else worked_record(x, y, b)
        print(question + rest)
        return
    if a.worked:
        if op != "*" or y >= B:
            raise SystemExit("a worked chain is a product's, `A * m` with m one digit")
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
