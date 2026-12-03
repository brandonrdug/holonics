#!/usr/bin/env python3
"""The unfolding world's reference: an evaluation written as the chain of its own steps (the formal thread, December 2).

Usage:
  python3 tools/unfold_world.py "8393 * 3"            the product's record as the unfolded world writes it, with its lag census
  python3 tools/unfold_world.py "25179 / 3"           the quotient's record with its remainder (the same lines, written upward)
  python3 tools/unfold_world.py "774 + 399"           a sum's record (two strands under one head), and `"774 - 399"` a difference's
  python3 tools/unfold_world.py --radix 100 "8393 * 3"   the same class walked two places a step (a coarser chain)
  python3 tools/unfold_world.py --worked "7583 * 5"      the product's worked chain: each step written as two plain records
  python3 tools/unfold_world.py --radix 7 --rules 1 "345 * 5"   the rules world: the same chain in radix seven under its table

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
    radix and only the records' answers differ (the record §13)."""
    lines = []
    if a < b:
        return lines, numeral(a * m, b)
    X, c, D = a, 0, ""
    while True:
        lines.append(f"{D + ' ' if D else ''}{numeral(X, b)} * {m} + {c}")
        p = (X % b) * m
        t = p + c
        lines.append(f"{X % b} * {m} = {numeral(p, b)}")
        lines.append(f"{numeral(p, b)} + {c} = {numeral(t, b)}")
        if X < b:
            return lines, numeral(a * m, b)
        X, c, D = X // b, t // b, str(t % b) + D


def worked_record(a, m, b=B):
    return record(f"{numeral(a, b)} * {m} = ", *worked_chain(a, m, b))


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
    p.add_argument("expression", nargs="?")
    p.add_argument("--radix", type=int, default=B)
    p.add_argument("--worked", action="store_true", help="a product's worked chain, with the count of its places by kind")
    p.add_argument("--rules", type=int, metavar="KEY", help="the rules world's passage for the product in --radix: the table drawn at KEY, the question and its worked chain")
    p.add_argument("--rules-panel", nargs=2, metavar=("OUT", "ASKS"), help="write the rules world's held panels: a row a held product, and a row a place that asks a record's answer")
    a = p.parse_args()
    if a.rules_panel:
        for path, rows in zip(a.rules_panel, rules_panel()):
            with open(path, "x") as f:
                f.write("".join(row + "\n" for row in rows))
            print(f"{path}: {len(rows)} rows")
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
