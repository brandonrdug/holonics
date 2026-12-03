#!/usr/bin/env python3
"""Controls of tools/unfold_world.py: the class every step keeps, the head's bound, the quotient as the product's chain read upward,
the surface's state lines (one length, held columns, each step one division of symbols on the line above) written downward for a
product and upward for a quotient, a sum's and a difference's lines (two strands, the head's operands at the edges of their
numbers), the world's reading of a written chain with a planted fault, a coarser chain as the same law at a higher radix, and the worked chain
(each step a state and two plain records, with every stated move checked on the text), in ten and in any radix under the table that
answers its records (the rules world), the table world (an expression of letters evaluated a meeting a step under a table drawn
afresh at every key), and the binary world (a multiplier of several places, and sums and differences worked in the product's form, in
radix two). Run by gate 1."""
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import unfold_world as u  # noqa: E402


def check(name, ok):
    if not ok:
        raise SystemExit(f"FAIL {name}")
    print(f"ok {name}")


def main():
    rng = random.Random(0x756E666F6C64)
    cases = [(0, 0), (0, 7), (7, 3), (8, 7), (9, 9), (8393, 3), (75473, 4), (99999, 9), (10000, 9), (12345678, 7)]
    cases += [(rng.randrange(10 ** rng.randrange(1, 9)), rng.randrange(10)) for _ in range(400)]

    # Every state of a product's chain names the product, the head's carry stays under the multiplier, and the chain ends spent.
    kept = bound = spent = True
    for a, m in cases:
        states = u.product_states(a, m)
        kept &= all(u.product_class(s, m) == a * m for s in states)
        bound &= all(c < max(m, 1) for _, c, _ in states)
        X, c, D = states[-1]
        spent &= X == 0 and c == 0 and u.number(D) == a * m
    check("a product's every state names the product", kept)
    check("the head's carry stays under the multiplier", bound)
    check("a product's chain ends with its operand spent and no carry", spent)

    # The quotient's chain is the product's read upward: the same states, the carry as the remainder.
    dual = True
    for _ in range(400):
        n, m = rng.randrange(1, 10 ** rng.randrange(1, 9)), rng.randrange(1, 10)
        up = u.quotient_states(n, m)
        down = u.product_states(n // m, m, carry=n % m)
        dual &= up == down[::-1] and up[-1][:2] == (n // m, n % m)
    check("a quotient's chain is the product's chain read upward, its carry the remainder", dual)

    # Sums and differences: two strands under one head.
    two = True
    for _ in range(400):
        x, y = rng.randrange(10 ** rng.randrange(1, 9)), rng.randrange(10 ** rng.randrange(1, 9))
        two &= all(u.sum_class(s) == x + y for s in u.sum_states(x, y))
        hi, lo = max(x, y), min(x, y)
        states = u.sum_states(hi, lo, sign=-1)
        two &= all(u.sum_class(s, sign=-1) == hi - lo for s in states) and states[-1][:3] == (0, 0, 0)
    check("a sum's and a difference's every state names the value", two)

    # A fold's unfolding is its scan: the count of a symbol, the class kept at every state.
    items = list("gsss")
    states = u.fold_states(lambda s, x: s + (x == "s"), 0, items)
    check("a count's scan keeps the count", [s for s, _ in states] == [0, 0, 1, 2, 3]
          and all(s + sum(x == "s" for x in rest) == 3 for s, rest in states))

    # The surface: a line is a state, `X * m + c D`. A product's lines have one length and one line a place after the first; the
    # operand and the settled digits stand at the columns they stood at one line back; the head's two results are the two results
    # of one division by the radix of symbols on the line above; the last step is the plain answer.
    surface = True
    for a, m in cases:
        lines, answer = u.product_chain(a, m)
        question, rest = u.product_record(a, m)
        surface &= (question + rest).split("\n")[1:] == lines + [answer] if lines else rest == answer
        surface &= answer == str(a * m) and len({len(l) for l in lines}) <= 1 and len(lines) == len(str(a)) - 1
        surface &= all(u.line_class(l) == a * m for l in lines)
        for above, line in zip([f"{a} * {m} + 0 "] + lines, lines):
            Xa, _, ca, Da, _ = u.read_line(above) if above in lines else (a, m, 0, (), 0)
            X, _, c, D, j = u.read_line(line)
            surface &= Xa // 10 == X and D[1:] == Da and Xa % 10 * m + ca == 10 * c + D[0]
            surface &= line[:j] == above[:j] and (not Da or line[-len(Da):] == above[-len(Da):])
            surface &= above[j] == str(Xa % 10) and (above not in lines or above[j + 8] == str(ca))
            surface &= line[j:j + 10] == f" * {m} + {c} {D[0]}"
    check("a product's lines hold one length, the operand's and the settled digits' columns, and the head's operands above", surface)
    check("the reference's sketch", u.product_record(8393, 3) == ("8393 * 3 = ", "\n839 * 3 + 0 9\n83 * 3 + 2 79\n8 * 3 + 1 179\n25179"))
    check("a single place is one step, the plain record", u.product_record(7, 3) == ("7 * 3 = ", "21") and u.quotient_record(7, 3) == ("7 / 3 = ", "2 r 1"))

    # The quotient's surface: the same states upward. Its lines name the dividend, have one length, hold their columns, and each
    # line's two results are the two results of one division by the multiplier of symbols on the line above; with the quotient's
    # leading zeros dropped they are the lines of the product of the quotient with the remainder carried in, read upward.
    upward = True
    for _ in range(400):
        n, m = rng.randrange(10 ** rng.randrange(1, 9)), rng.randrange(1, 10)
        lines, answer = u.quotient_chain(n, m)
        upward &= answer == f"{n // m} r {n % m}" and len({len(l) for l in lines}) <= 1 and len(lines) == len(str(n)) - 1
        upward &= all(u.line_class(l) == n and u.read_line(l)[2] < m for l in lines)
        down = u.product_states(n // m, m, carry=n % m)[::-1]
        down = [(0, 0, tuple(u.digits(n)))] * (len(str(n)) + 1 - len(down)) + down
        upward &= [u.read_line(l)[:1] + u.read_line(l)[2:4] for l in lines] == [(X, c, D) for X, c, D in down[1:-1]]
        for k, (above, line) in enumerate(zip([None] + lines, lines), start=1):
            Xa, _, ra, Da, _ = u.read_line(above) if above else (0, m, 0, tuple(u.digits(n)), 0)
            X, _, r, D, j = u.read_line(line)
            upward &= j == k and X == 10 * Xa + X % 10 and D == Da[1:] and 10 * ra + Da[0] == X % 10 * m + r
            if above:
                upward &= line[:k - 1] == above[:k - 1] and line[len(line) - len(D):] == above[len(above) - len(D):]
                upward &= above[k + 6] == str(ra) and above[k + 8] == str(Da[0]) and above[k + 2] == str(m)
    check("a quotient's lines are the product's states upward: one length, held columns, the head's operands above", upward)
    check("the quotient's sketch", u.quotient_record(25179, 3) == ("25179 / 3 = ", "\n0 * 3 + 2 5179\n08 * 3 + 1 179\n083 * 3 + 2 79\n0839 * 3 + 0 9\n8393 r 0"))
    with_zeros = [l.lstrip("0") or "0" for l in u.quotient_chain(25179, 3)[0]]
    check("past its leading zeros a quotient's lines are its product's, read upward", with_zeros[1:] == u.product_chain(8393, 3)[0][::-1])

    # A sum's and a difference's surface: two strands under one head. Every line names the value; a line follows the line above by one
    # division of three symbols that stand there at the edges of their numbers (the digit before each operator, the digit after the
    # second); a spent strand stands as `0`; the lines number one less than the longer operand's places, and the last step is the plain
    # answer.
    strands = True
    for _ in range(600):
        x, y = rng.randrange(10 ** rng.randrange(1, 8)), rng.randrange(10 ** rng.randrange(1, 8))
        for sign in (1, -1):
            a, c = (x, y) if sign > 0 else (max(x, y), min(x, y))
            op = "+" if sign > 0 else "-"
            lines, answer = u.sum_chain(a, c, sign)
            question, rest = u.sum_record(a, c, sign)
            strands &= (question + rest).split("\n")[1:] == lines + [answer] if lines else rest == answer
            strands &= answer == str(a + sign * c) and len(lines) == max(len(str(a)), len(str(c))) - 1
            strands &= all(u.line_class(l) == a + sign * c and u.line_operator(l) == (op, None) for l in lines)
            for above, line in zip([f"{a} {op} {c} {op} 0 "] + lines, lines):
                wa, w = above.split(" "), line.split(" ")
                Xa, Ya, ca, Da = int(wa[0]), int(wa[2]), int(wa[4]), wa[5]
                X, Y, cc, D = int(w[0]), int(w[2]), int(w[4]), w[5]
                strands &= (X, Y) == (Xa // 10, Ya // 10) and D[1:] == Da and cc in (0, 1) and w[1] == w[3] == op
                strands &= int(wa[0][-1]) + sign * int(wa[2][-1]) + sign * ca == sign * 10 * cc + int(D[0])
                strands &= w[0] == (wa[0][:-1] or "0") and w[2] == (wa[2][:-1] or "0")
    check("a sum's and a difference's lines name the value, and the head's operands are the edges of the line above", strands)
    check("the sum's sketch", u.sum_record(774, 399) == ("774 + 399 = ", "\n77 + 39 + 1 3\n7 + 3 + 1 73\n1173"))
    check("the difference's sketch", u.sum_record(774, 399, -1) == ("774 - 399 = ", "\n77 - 39 - 1 5\n7 - 3 - 1 75\n375"))
    check("a spent strand stands as zero, and a difference's answer drops its leading zeros",
          u.sum_record(1234, 56) == ("1234 + 56 = ", "\n123 + 5 + 1 0\n12 + 0 + 0 90\n1 + 0 + 0 290\n1290")
          and u.sum_record(100, 99, -1) == ("100 - 99 = ", "\n10 - 9 - 1 1\n1 - 0 - 1 01\n1") and u.sum_record(7, 8) == ("7 + 8 = ", "15"))

    # The world's reading of a written chain, with a planted fault (a ruler's null is held to a planted law).
    lines, answer = u.product_chain(8393, 3)
    check("the finest chain is kept, fine and whole", u.lawful(8393, "*", 3, lines + [answer]) == (True, True, True))
    check("a chain that skips lines is kept and whole, and not the finest", u.lawful(8393, "*", 3, [lines[0], lines[2], answer]) == (True, False, True))
    check("the bare answer is kept and whole", u.lawful(8393, "*", 3, [answer]) == (True, False, True))
    planted = [lines[0], lines[1].replace("2 79", "1 79"), lines[2], answer]
    check("a planted carry one low is read: the chain is not kept", u.lawful(8393, "*", 3, planted) == (False, False, True))
    check("a planted answer one digit long is read", u.lawful(8393, "*", 3, lines + ["243979"]) == (False, False, False))
    qlines, qanswer = u.quotient_chain(25180, 3)
    check("a quotient's chain is kept, fine and whole, and a planted remainder is read",
          u.lawful(25180, "/", 3, qlines + [qanswer]) == (True, True, True)
          and u.lawful(25180, "/", 3, [qlines[0], qlines[1].replace("1 180", "2 180")] + qlines[2:] + [qanswer]) == (False, False, True)
          and u.lawful(25180, "/", 3, qlines + ["8393 r 0"]) == (False, False, False))

    slines, sanswer = u.sum_chain(774, 399)
    check("a sum's chain is kept, fine and whole, a skipped line keeps it, and a planted carry is read",
          u.lawful(774, "+", 399, slines + [sanswer]) == (True, True, True)
          and u.lawful(774, "+", 399, [slines[1], sanswer]) == (True, False, True)
          and u.lawful(774, "+", 399, [slines[0].replace("+ 1 3", "+ 0 3"), slines[1], sanswer]) == (False, False, True)
          and u.lawful(774, "+", 399, slines + ["1273"]) == (False, False, False))
    dlines, danswer = u.sum_chain(774, 399, -1)
    check("a difference's chain is kept, fine and whole, and a sum's line in it is read",
          u.lawful(774, "-", 399, dlines + [danswer]) == (True, True, True)
          and u.lawful(774, "-", 399, [dlines[0], "7 + 3 + 1 75", danswer]) == (False, False, True))

    # A coarser chain is the same law at a higher radix: its states are every second state of the finer chain.
    coarse = True
    for a, m in cases:
        fine, wide = u.product_states(a, m), u.product_states(a, m, b=100)
        for k, (X, c, D) in enumerate(wide):
            if 2 * k < len(fine):
                Xf, cf, Df = fine[2 * k]
                coarse &= (X, c, u.number(D, 100)) == (Xf, cf, u.number(Df))
        coarse &= all(u.product_class(s, m, 100) == a * m for s in wide)
    check("a chain two places a step is the same class at radix one hundred", coarse)

    # The census counts the held columns: on the long sketch, the operand's and the settled digits' forty-two places.
    lines, _ = u.product_chain(12345678, 7)
    c = u.census(lines)
    check("the census reads the held places", c["places"] == 102 and c["held"] >= 42 and c["held"] + c["slid"] + c["other"] == 102)
    lines, _ = u.quotient_chain(86419746, 7)
    c = u.census(lines)
    check("the census reads a quotient's held places", c["held"] >= 42 and c["held"] + c["slid"] + c["other"] == c["places"])

    # The worked chain: each step a state and two plain records. Every state names the product; each record is true as a plain
    # record; every stated move holds on the text (the head's operands ten places back at every width and step, the carry 16 or 18,
    # the new settled digit two); the far moves span the operand's width and 30 to 35 places more; and the asks are the records'
    # answers, two a place.
    worked = moves = True
    far_by_width = {}
    for a, m in cases + [(rng.randrange(10 ** (w - 1), 10 ** w), rng.randrange(10)) for w in range(2, 9) for _ in range(60)]:
        lines, answer = u.worked_chain(a, m)
        question, rest = u.worked_record(a, m)
        text, sources = u.worked_sources(a, m)
        width = len(str(a))
        worked &= text == question + rest and answer == str(a * m) and len(lines) == (3 * width if width > 1 else 0)
        worked &= all(u.worked_class(l) == a * m and u.read_worked(l)[2] == m for l in lines[0::3])
        worked &= all(eval(l.split(" = ")[0]) == int(l.split(" = ")[1]) for l in lines if " = " in l)
        worked &= [text[i:j] for i, j in u.asks(text)] == ([l.split(" = ")[1] for l in lines if " = " in l] or [answer])
        at = len(text) - len(sources)
        worked &= at == len(question) + (1 if lines else 0)
        for j, (symbol, kind, lag) in enumerate(sources):
            moves &= text[at + j] == symbol and (kind not in ("near", "far") or text[at + j - lag] == symbol)
            moves &= kind != "near" or lag in (2, 3, 10, 16, 18)
            if kind == "far" and j > len(lines[0]):
                far_by_width.setdefault(width, set()).add(lag)
    check("a worked chain's states name the product, its records are plain records, and its asks are their answers", worked)
    check("a worked chain's every stated move holds on its text, the near ones at lags 2, 3, 10, 16 and 18", moves)
    check("a worked chain's far moves span the operand's width and 30 to 35 places more, so each added place moves them one on",
          all(far_by_width[w] <= set(range(w + 30, w + 36)) for w in range(2, 9)))
    check("the worked sketch", u.worked_record(7583, 5) == ("7583 * 5 = ", "\n7583 * 5 + 0\n3 * 5 = 15\n15 + 0 = 15\n5 758 * 5 + 1\n8 * 5 = 40\n40 + 1 = 41"
          "\n15 75 * 5 + 4\n5 * 5 = 25\n25 + 4 = 29\n915 7 * 5 + 2\n7 * 5 = 35\n35 + 2 = 37\n37915"))
    check("a worked chain of one place is the plain record", u.worked_record(7, 5) == ("7 * 5 = ", "35") and u.asks("7 * 5 = 35") == [(8, 10)])
    # The world's step from a chain as it stands: from a bare question its pieces are the worked record, line for line and answer
    # for answer; it reads her lines as written (a slipped carry is stepped from, never set back); and it reads only the last
    # state and what stands below it, so the lines above a state change nothing.
    stepped = blanket = True
    for a, m in cases + [(rng.randrange(10 ** (w - 1), 10 ** w), rng.randrange(10)) for w in range(1, 9) for _ in range(40)]:
        question, rest = u.worked_record(a, m)
        text = question
        while (piece := u.worked_next(text)) is not None:
            text += piece
        stepped &= text == question + rest
        lines = (question + rest).split("\n")
        for k in range(1, len(lines)):
            whole = u.worked_next("\n".join(lines[:k]))
            stepped &= whole == "\n" + lines[k]
            if " = " in lines[k]:
                cut = lines[k].index(" = ") + 3
                stepped &= u.worked_next("\n".join(lines[:k] + [lines[k][:cut]])) == lines[k][cut:]
            last = max(j for j in range(k) if j == 0 or u.read_worked(lines[j]) is not None)
            blanket &= last == 0 or u.worked_next("\n".join(lines[last:k])) == whole
    check("the world's steps from a bare question are the worked record, a record's answer on its own line", stepped)
    check("the world's step reads the last state and the lines below it and nothing above", blanket)
    check("the world steps from her lines as written",
          u.worked_next("7583 * 5 = \n7583 * 5 + 0\n3 * 5 = 15\n15 + 0 = 15\n5 758 * 5 + 2") == "\n8 * 5 = 40"
          and u.worked_next("5 758 * 5 + 2\n8 * 5 = 30") == "\n30 + 2 = 32" and u.worked_next("5 758 * 5 + 2\n8 * 5 = 30\n30 + 2 = 32") == "\n25 75 * 5 + 3"
          and u.worked_next("915 7 * 5 + 2\n7 * 5 = 35\n35 + 2 = 37") == "\n37915" and u.worked_next("5 758 * 5 + 2\n9 * 5 = ") == "45"
          and u.worked_next("5 758 * 5 + 2\n8 * 5 = 40\n41 + 1 = ") == "42")
    check("the world reads no chain where a line is none of its kinds, and none past the answer",
          u.worked_next("7583 * 5 = \n7583 * 5 + 0\n3 + 5 = 8") is None and u.worked_next("7583 + 5 = ") is None
          and u.worked_next("7 * 5 = 35") is None and u.worked_next("915 7 * 5 + 2\n7 * 5 = 35\n35 + 2 = 37\n37915") is None
          and u.worked_next("7583 * 5 = \nseven") is None)
    check("a worked state with a carry one low names another class",
          u.worked_class("15 75 * 5 + 4") == 37915 and u.worked_class("15 75 * 5 + 3") == 37815 and u.worked_class("5 * 5 = 25") is None)

    # The rules world (the record §13): the worked chain in any radix under the table that answers each of its records.
    stepped = kept = table = True
    for _ in range(400):
        b = rng.randrange(3, 11)
        m, a = rng.randrange(2, b), rng.randrange(b ** rng.randrange(1, 6))
        question, rest = u.worked_record(a, m, b)
        text = question
        while (piece := u.worked_next(text, b)) is not None:
            text += piece
        stepped &= text == question + rest
        lines, answer = u.worked_chain(a, m, b)
        kept &= all(u.worked_class(line, b) == a * m for line in lines[::3]) and u.numeral_value(answer, b) == a * m
        key = rng.getrandbits(64)
        menu = u.rules_menu(a, m, b, key)
        records = sorted({line for line in lines if " = " in line} or {question + answer})
        expressions = [line.split(" = ")[0] for line in menu]
        true = all((r := u.read_record(line, "*", b) or u.read_record(line, "+", b)) is not None
                   and r[2] == (r[0] * r[1] if " * " in line else r[0] + r[1]) for line in menu)
        table &= (all(line in menu for line in records) and len(set(expressions)) == len(expressions) and true
                  and (len(menu) == 2 * len(records) or (b == 3 and len(records) < len(menu) <= 9)) and menu == u.rules_menu(a, m, b, key)
                  and u.rules_passage(a, m, b, key) == ("".join(line + "\n" for line in menu) + question, rest))
    check("the worked chain in a radix of 3 to 10: the world's steps from a bare question are its record", stepped)
    check("every state of a chain in any radix names the product, and so does its answer", kept)
    check("the table above a rules question holds each record its chain writes once, as many others (radix three's whole table where it has fewer), each a true record of the radix, no expression twice", table)
    check("a radix changes the records' answers and never the step",
          u.worked_next("3 * 5 = ", 7) == "21" and u.worked_next("3 * 5 = ") == "15" and u.worked_record(180, 5, 7)[1].endswith("\n2424")
          and u.worked_next("345 * 5 + 0\n5 * 5 = 34", 7) == "\n34 + 0 = 34" and u.worked_next("345 * 5 + 0\n5 * 5 = 34\n34 + 0 = 34", 7) == "\n4 34 * 5 + 3"
          and u.worked_next("8 * 5 = ", 7) is None and u.worked_next("345 * 7 = ", 7) is None and u.worked_record(7583, 5, 10) == u.worked_record(7583, 5))
    check("the table is drawn by the world's own mixer, the same wherever it is drawn",
          u.rules_menu(180, 5, 7, 1) == ["34 + 0 = 34", "21 + 3 = 24", "4 * 5 = 26", "21 + 5 = 26", "5 * 5 = 34", "3 + 2 = 5", "26 + 3 = 32",
                                         "3 * 6 = 24", "5 * 3 = 21", "3 * 5 = 21", "3 * 3 = 12", "24 + 4 = 31"])
    draws = [u.rules_draw(k) for k in range(600)]
    panel = [u.rules_draw(k, True) for k in range(200)]
    check("a section's draw is never of the held radix nor a held expression, and a panel's draw is one or the other",
          all(b != u.RULES_HELD_RADIX and not u.held(f"{u.numeral(a, b)} * {m}") and 3 <= b <= 10 and 2 <= m < b and a < b ** 5 for a, m, b in draws)
          and all(b == u.RULES_HELD_RADIX or u.held(f"{u.numeral(a, b)} * {m}") for a, m, b in panel)
          and {b for _, _, b in draws} == {3, 4, 5, 6, 8, 9, 10} and u.rules_record(3)[2] == u.rules_draw(3)[2])
    rows, ask_rows = (([line.split("\t") for line in part]) for part in u.rules_panel())
    by_name = {name: (prompt, ref) for name, prompt, ref in rows}
    panel_held = len(by_name) == len(rows) and len({r[0] for r in ask_rows}) == len(ask_rows)
    for name, prompt, ref in rows:
        b = int(name.split(":")[1].split("-")[0][1:])
        expression = prompt.split("\\n")[-1][:-3]
        panel_held &= (b == u.RULES_HELD_RADIX or u.held(expression)) and len(expression.split(" ")[0]) == int(name.split("-w")[1].split(":")[0])
    for name, prompt, ref in ask_rows:
        whole = "".join(by_name[name.rsplit(":a", 1)[0]])
        b = int(name.split(":")[1].split("-")[0][1:])
        line = prompt.split("\\n")[-1]
        r = u.read_record(line + ref, "*", b) or u.read_record(line + ref, "+", b)
        panel_held &= whole.startswith(prompt + ref) and r is not None and r[2] == (r[0] * r[1] if " * " in line else r[0] + r[1]) and (line + ref) in prompt.split("\\n")
    check("the rules panel's rows are held (the held radix's, or a held expression), and each ask is a record of its row's chain that stands, whole, in the table above it",
          panel_held and {int(n.split(":")[1].split("-")[0][1:]) for n in by_name} == set(range(3, 11)))

    # The table world (the record of December 3): an expression of letters evaluated a meeting a step under the table above it.
    stepped = kept = moved = drawn = shown = True
    for key in range(600):
        table, expressions = u.table_draw(key)
        question, rest = u.table_passage(table, expressions, key)
        text = question
        while (piece := u.table_next(text)) is not None:
            text += piece
        stepped &= text == question + rest
        e = expressions[-1]
        lines, answer = u.table_chain(e, table)
        value = u.table_value(e, table)
        kept &= (answer == value and len(lines) == 2 * (u.table_leaves(e) - 2) and all(u.table_value(u.table_read(l[:-3]), table) == value for l in lines[1::2])
                 and all((r := u.table_line(l)) is not None and table[r[:3]] == r[3] for l in lines[::2]))
        shown &= all(u.table_read(u.table_show(x)) == x for x in expressions)
        sources, whole = u.table_sources(question, e, table), question + rest
        moved &= len(sources) == len(rest) and all(ch == whole[len(question) + k] and (lag == 0 or whole[len(question) + k - lag] == ch) for k, (ch, _, lag) in enumerate(sources))
        moved &= all(lag > 0 for _, kind, lag in sources if kind in ("meeting", "held", "value", "slid")) and sum(kind == "table" for _, kind, _ in sources) == u.table_leaves(e) - 1
        menu, values, signs = u.table_menu(table, key), {x for x, _, _ in table}, {t for _, t, _ in table}
        drawn &= (len(menu) == len(values) ** 2 * len(signs) and len({l.split(" = ")[0] for l in menu}) == len(menu) and question.startswith("".join(l + "\n" for l in menu))
                  and 2 <= len(values) <= 4 and values <= set(u.TABLE_LETTERS) and 1 <= len(signs) <= 2 and signs <= set(u.TABLE_SIGNS) and not u.held(question[:-3])
                  and 1 <= len(expressions) <= 3 and all(2 <= u.table_leaves(x) <= 6 for x in expressions) and not set(question + rest) & set(u.TABLE_HELD_LETTERS)
                  and u.table_record(key) == (question, rest))
    check("the table world's steps from a bare question are its record, with nothing handed to the step but the text", stepped)
    check("every question of a table chain names one value, its records are the table's lines, and its last answer is the value", kept)
    check("an expression is read back from the line it is written as", shown)
    check("every moved place of a table chain holds its source's symbol at its lag, and the table is asked once a meeting", moved)
    check("a section's table record: a whole table of two to four letters under one or two signs, one to three expressions of two to six values, no held letter and no held passage", drawn)
    T = "a * a = b\na * b = a\nb * a = a\nb * b = b\n"
    check("the table world steps from her lines as written",
          u.table_next(T + "a * b * b = ") == "\na * b = a" and u.table_next(T + "a * b * b = \na * b = b") == "\nb * b = "
          and u.table_next(T + "a * b * b = \na * b = b\nb * b = ") == "b" and u.table_next(T + "a * b = ") == "a"
          and u.table_next(T + "a * ( b * a ) = ") == "\nb * a = a" and u.table_next(T + "a * ( b * a ) = \nb * a = a") == "\na * a = "
          and u.table_next(T + "a * ( b * a * b ) = \nb * a = a") == "\na * ( a * b ) = " and u.table_next(T + "a * b * b = \nb * b = ") == "b"
          and u.table_next(T + "a * b * a = \na * b = a\na * a = b\nb * a * ( a * b ) = ") == "\nb * a = a")
    check("the table world reads no chain where a line is none of its kinds, where the table has no line, and none past the answer",
          u.table_next(T + "a * b = a") is None and u.table_next(T + "a * b * b = \na * b = a\na * b = a") is None and u.table_next(T + "a * c = ") is None
          and u.table_next(T + "a * b * b = \na * ") is None and u.table_next(T + "a * ( b ) = ") is None and u.table_next(T + "( a * b ) * b = ") is None
          and u.table_next(T) is None and u.table_next("a * b * b = ") is None and u.table_value(("a", "*", "c"), {("a", "*", "b"): "a"}) is None)
    check("the first meeting is the first place two values stand with one sign between them, and its parentheses go with it where it stood alone",
          u.table_meeting(u.table_read("a * b * ( c + d )")) == ("a", "*", "b", 0, False) and u.table_meeting(u.table_read("a * ( b + ( c + d ) ) * e")) == ("c", "+", "d", 12, True)
          and u.table_meeting(u.table_read("a * ( b + c + d )")) == ("b", "+", "c", 6, False) and u.table_show(u.table_put(u.table_read("a * ( b + c ) * e"), "z")) == "a * z * e"
          and u.table_show(u.table_put(u.table_read("a * ( b + c + d )"), "z")) == "a * ( z + d )")
    check("the table world is drawn by the world's own mixer, the same wherever it is drawn",
          u.TABLE_HELD_LETTERS == "egrsvw"
          and u.table_record(261) == ("d & d = n\nn & n = d\nn & d = d\nd & n = n\nn & ( n & d ) & ( n & n ) = ", "\nn & d = d\nn & d & ( n & n ) = \nn & d = d\nd & ( n & n ) = \nn & n = d\nd & d = n")
          and u.table_record(9) == ("c * c = h\nc & h = c\nh * h = h\nh & h = h\nh * c = c\nc & c = h\nh & c = c\nc * h = c\nc & c * ( h & c ) = ", "\nc & c = h\nh * ( h & c ) = \nh & c = c\nh * c = c")
          and u.table_record(323, True) == ("k * q = k\nk * k = k\nq * k = q\nq * q = q\nq * q = ", "q"))
    rows, ask_rows = (([line.split("\t") for line in part]) for part in u.table_panel())
    by_name = {name: (prompt, ref) for name, prompt, ref in rows}
    panel_held = len(by_name) == len(rows) == 54 and len({r[0] for r in ask_rows}) == len(ask_rows)
    for name, prompt, ref in rows:
        text = prompt.replace("\\n", "\n")
        last = u.table_read(text.split("\n")[-1][:-3])
        letters = set(text) & set(u.TABLE_ALPHABET)
        panel_held &= (letters <= set(u.TABLE_HELD_LETTERS) if ":letters-" in name else u.held(text[:-3]) and not letters & set(u.TABLE_HELD_LETTERS))
        panel_held &= u.table_leaves(last) == int(name.split("-L")[1].split(":")[0]) and ("(" in u.table_show(last)) == ("nested" in name)
        stepped_text = text
        while (piece := u.table_next(stepped_text)) is not None:
            stepped_text += piece
        panel_held &= stepped_text == text + ref.replace("\\n", "\n")
    for name, prompt, ref in ask_rows:
        whole = "".join(by_name[name.rsplit(":a", 1)[0]])
        lines = prompt.split("\\n")
        panel_held &= whole.startswith(prompt + ref) and (lines[-1] + ref) in lines[:-1] and u.table_next(prompt.replace("\\n", "\n")) == ref
    check("the table panel's rows are held (a held passage, or held letters alone), the world's steps write each reference, and each ask is a line that stands in the table above it", panel_held)

    # The binary world (the lead's draft of December 3): the worked chain with a multiplier of several places, and sums and
    # differences in the product's form, in radix two.
    answered = sized = recorded = True
    for _ in range(2000):
        b = rng.choice([2, 2, 2, 3, 7, 10])
        x, y = rng.randrange(b ** rng.randrange(1, 9)), rng.randrange(b ** rng.randrange(1, 9))
        m = rng.randrange(2, 40)
        def records_true(lines):
            ok = True
            for line in lines:
                if " = " not in line:
                    continue
                left, right = line.split(" = ")
                p, o, q = left.split(" ")
                p, q = u.numeral_value(p, b), u.numeral_value(q, b)
                value = p * q if o == "*" else p + q if o == "+" else p - q
                ok &= u.numeral_value(right, b) == value and value >= 0
            return ok
        lines, answer = u.worked_chain(x, m, b)
        answered &= u.numeral_value(answer, b) == x * m
        recorded &= records_true(lines)
        for sign in (1, -1):
            X, Y = (max(x, y), min(x, y)) if sign < 0 else (x, y)
            lines, answer = u.worked_sum_chain(X, Y, sign, b)
            answered &= u.numeral_value(answer, b) == X + sign * Y
            sized &= len(lines) == (0 if X < b and Y < b else 3 * max(len(u.digits(X, b)), len(u.digits(Y, b))))
            recorded &= records_true(lines)
    check("a worked chain with a multiplier of several places, and a sum's and a difference's, answer the expression in every radix", answered)
    check("a sum's and a difference's chain write three lines a place of the longer operand, and every record they write is true and never negative", sized and recorded)
    check("a multiplier of one place writes the product's chain as before",
          u.worked_record(7583, 5) == ("7583 * 5 = ", "\n7583 * 5 + 0\n3 * 5 = 15\n15 + 0 = 15\n5 758 * 5 + 1\n8 * 5 = 40\n40 + 1 = 41\n15 75 * 5 + 4\n5 * 5 = 25\n25 + 4 = 29\n915 7 * 5 + 2\n7 * 5 = 35\n35 + 2 = 37\n37915"))
    check("a binary product's head multiplies a digit by the multiplier and adds a carry of several places",
          u.worked_record(11, 5, 2) == ("1011 * 101 = ", "\n1011 * 101 + 0\n1 * 101 = 101\n101 + 0 = 101\n1 101 * 101 + 10\n1 * 101 = 101\n101 + 10 = 111"
                                                       "\n11 10 * 101 + 11\n0 * 101 = 0\n0 + 11 = 11\n111 1 * 101 + 1\n1 * 101 = 101\n101 + 1 = 110\n110111")
          and u.worked_sum_record(16, 7, -1, 2)[1].split("\n")[2:4] == ["1 + 0 = 1", "10 - 1 = 1"])
    draws = [u.binary_draw(k) for k in range(900)]
    check("a section's binary draw is a product with a multiplier of two or three places, a sum or a difference whose first operand is the larger, never held",
          all(not u.held(u.binary_expression(op, x, y)) and x < 256 and (2 <= y < 8 if op == "*" else y < 256) and (op != "-" or x >= y) for op, x, y in draws)
          and {op for op, _, _ in draws} == set("*+-") and all(u.held(u.binary_expression(*u.binary_draw(k, True))) for k in range(100)))
    rows = [line.split("\t") for line in u.binary_panel()]
    groups = {}
    for name, _, _ in rows:
        groups[name.rsplit(":", 1)[0]] = groups.get(name.rsplit(":", 1)[0], 0) + 1
    check("the binary panel's rows are held, at most eight a kind and width and eight at every width from six places, and each reference is the world's record of its question",
          len({r[0] for r in rows}) == len(rows) and all(v <= 8 for v in groups.values())
          and all(groups.get(f"binary:{k}-w{w}") == 8 for k in ("product", "sum", "difference") for w in (6, 7, 8))
          and all(u.held(prompt[:-3]) and prompt + ref.replace("\\n", "\n") == "".join(u.worked_record(u.numeral_value(prompt.split(" ")[0], 2), u.numeral_value(prompt.split(" ")[2], 2), 2)
                  if " * " in prompt else u.worked_sum_record(u.numeral_value(prompt.split(" ")[0], 2), u.numeral_value(prompt.split(" ")[2], 2), 1 if " + " in prompt else -1, 2))
                  for _, prompt, ref in rows))


if __name__ == "__main__":
    main()
