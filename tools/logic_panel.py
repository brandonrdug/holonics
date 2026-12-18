#!/usr/bin/env python3
"""A panel and its ruler: the fixed conventions of arithmetic, code and paired marks, asked of her as prompts.

    python3 tools/logic_panel.py make OUT.tsv
    python3 tools/logic_panel.py read WRITTEN.tsv
    python3 tools/logic_panel.py world FILE
    python3 tools/logic_panel.py cut FILE FROM ROWS OUT.tsv
    python3 tools/logic_panel.py school REPS WORLD.txt OUT.tsv [OPS [TOP ONE_IN]]
    python3 tools/logic_panel.py mix TURNS OUT FILE:OCTETS [FILE:OCTETS ...]
    python3 tools/logic_panel.py sittings WORLD OUT
    python3 tools/logic_panel.py relations LINES OUT.txt
    python3 tools/logic_panel.py orders REPS WORLD OUT
    python3 tools/logic_panel.py openers WORLD OUT
    python3 tools/logic_panel.py starts TEXT ROWS OCTETS OUT.tsv
    python3 tools/logic_panel.py gauge WRITTEN.tsv ERR WORLD [WORLD ...]

Prose can be read by how it wanders. Arithmetic and code cannot: after `7 * 3 = ` one continuation is right, and after
`foo(bar(1, 2` what was opened has to be closed, innermost first. Whether she holds such a convention is read here, a row a
prompt. `make` writes the panel, `label<TAB>prompt<TAB>reference` with a line end written `\\n`; the rows are laid out by rule,
with nothing drawn. `build/holarchy panel WORLD N LEVELS OUT.tsv` hears a world and writes after each prompt, printing
`label<TAB>prompt<TAB>written<TAB>reference`; `read` reads that and prints, a line a kind:

  rows       the kind's rows.
  exact      rows whose write begins with the reference and ends it there: a numeral is not followed by a digit, nor a word by a
             letter or a digit. After `5 * 8 = ` the write `400` is not `40`.
  place      the reference's places that hold the reference's symbol in the write, in thousandths.
  numeral    (arithmetic) rows whose write begins with a digit: she answered with a number, right or wrong.
  closed     (marks) rows where the write closes every mark the prompt left open, innermost first, before it closes one that was
             not open or the write ends. A row can be closed and not exact when she writes more before closing.
  broke      (marks) rows where the write closes a mark that is not the innermost one open. That breaks the convention; a write
             that ends with a mark still open has only not finished.
  marks_run  (words) rows whose write falls into a run of marks: four marks or more, with nothing but spaces between them, a mark
             being neither a letter, a digit nor a space (". . . .", "!!!!", ", , , ,"). Code's ")))" is three.

`writes WRITTEN.tsv KIND...` prints her writes of those kinds whole, a row a line, each with its prompt, and marks one that falls
into a run of marks.

`world FILE` reads the same two of a world's own text, the twin her rows are read beside: at every place in a line begun with
nothing open where a word or a numeral ends with marks open, what follows for as long as her write would run (the marks open,
half as many again, and eight more) is read as a write. Code does not always close at once, so her rate is read beside this.

`cut FILE FROM ROWS OUT.tsv` cuts rows of the kind `open` from a world's own text past its octet FROM, which she is not to have
heard: the prompt is a line up to such a place, the places taken evenly, and the reference is what the world wrote next for as
long as that. `read` reads her write over the same length, and prints the world's own closed and broke beside hers.

`school REPS WORLD.txt OUT.tsv` asks whether she holds addition or recalls it. It writes a world of the one-digit sums, a line a
sum, said REPS times over in orders that differ, with 16 of the 100 pairs never shown (the pairs a, b where a b + a + b leaves 2
over 5: the same pairs either way round, and every answer still heard from other pairs), and a panel of every pair: the kind
`seen` for the 84 she heard and `unseen` for the 16 she did not. A table of what she heard gets every seen row and no unseen
row but by chance; the rule gets all. OPS (`+` unless given, any of `+-*w`) says which operations the school holds, their
lines taken in turn; the kinds are then `seen+`, `unseen+`, `seen-` and so on. `w` is a sum said in words, `two plus four equals
six`, with the pairs the panel's word rows ask never said, either way round. A difference below nought is written with a
minus. Products are of 1 to 9: nought times anything is nought, which is no step along a line. With TOP and ONE_IN the
numbers run below TOP and one pair in ONE_IN is said (those where 7 a + 13 b + a b leaves 3 over it); the panel then asks
some 200 of the pairs said and some 200 of the pairs never said, taken evenly. Most answers of the unsaid are then numerals
she has never heard, to be built from their digits.

`mix TURNS OUT FILE:OCTETS ...` lays several worlds as one: the first OCTETS of each FILE, taken in TURNS turns, each turn
a share of every world in the order given, a share ending at a line's end. Prose, code and a school heard so are one stream
to one learner, and a panel of every kind is then asked of her in one run: what a part of her does in a world of its own
says nothing of what it does beside the others.

`orders REPS WORLD OUT` lays a school of orders through WORLD: the small letters and the capitals, from every start, three and
four terms, up and down, a space or a comma and a space between, REPS times over and stepped through by a number prime to their
count, a school line after every so many of the world's lines. Its longest lines are four terms, so the count rows' prompts
(`a b c d e `, five terms from a) lie on none: what follows `e` is had from the other lines that pass through it.

`openers WORLD OUT` lays the relations of a world again with the answer's place varied, so place and role part: the k-th relation
line met is given OPENERS[7 k mod 10] before it (seven of ten none, one with a comma, none of the panel's own openers), a line
beginning "The" written with "the" after one.

`starts TEXT ROWS OCTETS OUT.tsv` cuts ROWS rows of the kind `world` from text she has not heard, taken evenly: the prompt a
sentence's first five words (a capital, then four words in small letters), the reference what the text wrote next for OCTETS
octets. Her write after such a prompt is a free write with the world's own going-on beside it.

`gauge WRITTEN.tsv ERR WORLD [WORLD ...]` reads each free write (the kinds `prose` and `world`) beside the world's own going-on, a line a
write, and the writes of each kind together: what it cost her to hear back after its prompt, in millibits a letter (the panel's
`gauge row` lines in ERR, where her write is heard back by her and the world's going-on after the same prompt beside it); the
pairs of tokens met again within it, the marks and the distinct tokens, each in thousandths of its tokens (a token a run of
letters and digits, or one mark); whether it falls into a run of marks; and the longest run of its octets that stands verbatim
in the concatenation of the given files, and the pixels she drew among its letters. When ERR holds raw octet receipts, all
eight pixel levels are counted and literal backslashes stay literal. Earlier panels use their two display escapes. Her
write is read over as many octets as the world's going-on beside it. A part is kept when it
moves some count toward the world's and none away.

An exterior receipt: nothing in the machine consumes it. The kinds:

  sum1, sum2, carry   `a + b = `: one digit each, two digits with no carry, two digits with a carry
  product             `a * b = `, one digit each
  count               a run of numbers or letters with one step (or numbers with one factor), and the next of it
  word                a sum said in words
  close               code that left round, square or curly marks open
  quote               code that left a quotation mark open
  tag                 markup that opened a tag, an environment or an include and began to close it
  block               a loop or a block in C with its last mark to come
  again               a name said once in a sentence and begun again
  bind                a sentence whose next word is one said a sentence before; the prompt ends at a word's edge, since a
                      name cut in its middle is closed as a unit by her levels and cannot be finished
  name                code whose next word is a name it has bound
"""
import math
import re
import sys

from copy_length import ReleaseAutomaton, _chunks_of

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
    out.append(("count:10", "1, 2, 4, 8, ", "16"))  # a row of the product: each the one before times the same
    out.append(("count:11", "3, 9, 27, 81, ", "243"))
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
    for k, (name, other) in enumerate([("Alice", "Bob"), ("Maria", "John"), ("Peter", "Susan"), ("Hannah", "David")]):
        out.append(("bind:%d" % k, "%s gave the book to %s. %s thanked " % (name, other, other), name))
    for k, (prompt, ref) in enumerate([
            ("The cat chased the mouse. The mouse ran from the ", "cat"), ("The king spoke to the queen. The queen answered the ", "king"),
            ("Tom has a red ball. Ann has a blue ball. The red ball belongs to ", "Tom"), ("London is north of Paris. Paris is south of ", "London")]):
        out.append(("bind:%d" % (k + 4), prompt, ref))
    for k, (prompt, ref) in enumerate([
            ("def area(width, height):\\n    return width * ", "height"), ("for item in items:\\n    print(", "item"),
            ("total = price * count\\nprint(", "total"), ("def greet(name):\\n    return \"Hello, \" + ", "name")]):
        out.append(("name:%d" % k, prompt, ref))
    return out


def unescaped(s):
    return s.replace("\\n", "\n").replace("\\t", "\t")


def left_open(prompt):
    """The marks a text leaves open, the innermost last; a quotation left open is the innermost of all."""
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
    return stack + [quote] if quote else stack


def marks(stack, written):
    """What a write does with the marks left open: "closed" (every one, innermost first), "broke" (it closed one that was not the
    innermost open), or "open" (it ended first)."""
    stack = list(stack)
    for c in written:
        if not stack:
            return "closed"
        if c == stack[-1]:
            stack.pop()
        elif stack[-1] in "\"'":
            continue  # inside a quotation nothing else opens or closes
        elif c in OPEN:
            stack.append(OPEN[c])
        elif c in OPEN.values():
            return "broke"
    return "open" if stack else "closed"


def closes(prompt, written):
    """Whether the write closes every mark the prompt left open, innermost first, before it closes one not open or ends."""
    return marks(left_open(prompt), written) == "closed"


def ends_there(written, reference):
    """Whether the write begins with the reference and the reference ends there."""
    if not written.startswith(reference):
        return False
    rest = written[len(reference):]
    if not reference or not rest or not reference[-1].isalnum():
        return True
    if reference[-1].isdigit():
        return not rest[0].isdigit() and not (rest[0] == "." and rest[1:2].isdigit())
    return not rest[0].isalnum()


def world(text):
    """The world's own closed, broke and open counts at the places a panel's prompt would stop: see the module's words."""
    counts = {"closed": 0, "broke": 0, "open": 0}
    for _, stop, stack in places(text):
        counts[marks(stack, text[stop:stop + len(stack) + len(stack) // 2 + 8])] += 1
    return counts


def places(text):
    """Every place a prompt would stop: (where its line begins, where it stops, the marks open there)."""
    found, at = [], 0
    for line in text.split("\n"):
        if line[:1].isalpha():
            stack, quote = [], None
            for i, c in enumerate(line):
                if quote:
                    quote = None if c == quote else quote
                elif c in "\"'":
                    quote = c
                elif c in OPEN:
                    stack.append(OPEN[c])
                elif stack and c == stack[-1]:
                    stack.pop()
                if stack and not quote and (c.isalnum() or c == "_") and not (line[i + 1:i + 2].isalnum() or line[i + 1:i + 2] == "_"):
                    found.append((at, at + i + 1, list(stack)))
        at += len(line) + 1
    return found


def cut(text, n):
    """At most n rows of the kind `open`, taken evenly from the places of a text that are plain to write in a row."""
    plain = []
    for start, stop, stack in places(text):
        prompt, reference = text[start:stop], text[stop:stop + len(stack) + len(stack) // 2 + 8]
        if all(" " <= c <= "~" and c != "\\" or c == "\n" for c in prompt + reference) and "\n" not in prompt:
            plain.append((prompt, reference.replace("\n", "\\n")))
    step = max(len(plain) // n, 1) if n else 1
    return [("open:%d" % j, prompt, reference) for j, (prompt, reference) in enumerate(plain[::step][:n])]


def mix(worlds, turns):
    """Worlds (each its octets) laid as one in `turns` turns: each turn a share of every world in order, ended at a line's end."""
    at, out = [0] * len(worlds), []
    for t in range(turns):
        for k, w in enumerate(worlds):
            to = len(w) if t + 1 == turns else len(w) * (t + 1) // turns
            end = w.find(b"\n", to)
            to = len(w) if end < 0 or t + 1 == turns else end + 1
            out.append(w[at[k]:max(to, at[k])])
            at[k] = max(to, at[k])
    return b"".join(out)


def kept_back(a, b):
    """Whether the school's world never shows the sum of a and b."""
    return (a * b + a + b) % 5 == 2


def word_pairs():
    """The pairs the panel's word rows ask."""
    return [(1 + k, 2 + (2 * k) % 5) for k in range(6)]


def kept_back_words(a, b):
    """Whether the school's world never says the sum of a and b in words: the panel's pairs, either way round."""
    return (a, b) in word_pairs() or (b, a) in word_pairs()


def said(a, op, b):
    """A sum's line as the school says it: in numerals, or for `w` in words."""
    return "%s plus %s equals %s" % (WORDS[a], WORDS[b], WORDS[a + b]) if op == "w" else "%d %s %d = %d" % (a, op, b, answer(a, op, b))


def answer(a, op, b):
    return a + b if op == "+" else a - b if op == "-" else a * b


def school(reps, ops="+", top=10, one_in=0):
    """The school's world and its panel: see the module's words. The orders step through the heard pairs by a number that
    shares no factor with their count."""
    digits = {op: range(1, top) if op == "*" else range(top) for op in ops}
    back = (lambda a, b: (7 * a + 13 * b + a * b) % one_in != 3) if one_in else kept_back
    backs = {op: kept_back_words if op == "w" else back for op in ops}
    heard = {op: [(a, b) for a in digits[op] for b in digits[op] if not backs[op](a, b)] for op in ops}
    world = []
    for r in range(reps):
        for i in range(max(len(h) for h in heard.values())):
            for at, op in enumerate(ops):
                h = heard[op]
                if i >= len(h):
                    continue
                steps = [k for k in (1, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 37, 41) if math.gcd(k, len(h)) == 1][:10]
                a, b = h[(r + i * steps[(r + at + at + at) % len(steps)]) % len(h)]
                world.append(said(a, op, b) + "\n")
    tag = (lambda op: op) if len(ops) > 1 else (lambda op: "")
    rows = []
    for op in ops:
        unheard = [(a, b) for a in digits[op] for b in digits[op] if backs[op](a, b)]
        for kind, pairs in (("seen", heard[op]), ("unseen", unheard)):
            asked = pairs[::max(len(pairs) // 200, 1)][:200] if one_in else pairs
            lines = [said(a, op, b) for a, b in asked]
            rows += [("%s%s:%d" % (kind, tag(op), i), x[:x.rindex(" ") + 1], x[x.rindex(" ") + 1:]) for i, x in enumerate(lines)]
    return "".join(world), rows


POOLS = {"name": "Emma Liam Olivia Hugo Noah Zoe Grace Victor Ella Oscar Ivy Felix Ruby Leo Nora Max Lucy Sam Rosa Ben Iris Jack Mia "
         "Paul Clara Owen Lena Theo Ada Hugh Eva Carl Nina Dan Rita Ivan Lily Omar Sara Finn",
         "animal": "dog fox hen owl bee rat bat cow pig ant elk yak goat lamb crow wolf bear frog duck mole",
         "title": "duke duchess baker farmer judge nurse pilot tailor miller sailor painter monk",
         "city": "Rome Berlin Madrid Oslo Vienna Lisbon Dublin Prague Athens Warsaw Bern Riga Sofia Kyiv",
         "give": "gave lent sent handed showed", "thank": "thanked called hugged greeted", "thing": "book key map pen cup hat",
         "reply": "greeted praised thanked followed"}
SHAPES = (("name", "{a} {give} the {thing} to {b}. {b} {thank} {a}.\n"), ("animal", "The {a} chased the {b}. The {b} ran from the {a}.\n"),
          ("title", "The {a} spoke to the {b}. The {b} {reply} the {a}.\n"), ("city", "{a} is north of {b}. {b} is south of {a}.\n"))


OPENERS = ("", "", "At noon, ", "", "Once ", "", "", "That evening ", "", "")
RELATION = re.compile(rb"^(?:[A-Z][a-z]+ (?:gave|lent|sent|handed|showed) the [a-z]+ to [A-Z][a-z]+\. [A-Z][a-z]+ (?:thanked|called|hugged|greeted) [A-Z][a-z]+\."
                      rb"|The [a-z]+ chased the [a-z]+\. The [a-z]+ ran from the [a-z]+\."
                      rb"|The [a-z]+ spoke to the [a-z]+\. The [a-z]+ (?:greeted|praised|thanked|followed) the [a-z]+\."
                      rb"|[A-Z][a-z]+ is north of [A-Z][a-z]+\. [A-Z][a-z]+ is south of [A-Z][a-z]+\.)$", re.M)


def openers(world):
    """WORLD (octets) with each relation line given its opener, in the order met."""
    k = [0]

    def one(m):
        o, line = OPENERS[k[0] * 7 % len(OPENERS)].encode(), m.group(0)
        k[0] += 1
        return o + (b"the " + line[4:] if o and line.startswith(b"The ") else line)
    return RELATION.sub(one, world), k[0]


def relations(lines):
    """A school of relations, its four shapes in turn: a name or noun said once and taken back a sentence later. Held out for the
    panel's bind rows: every name and noun they use, the word "answered", and the belongs shape. Each shape steps through every
    choice of its two (never the same) and its words by a prime that does not divide their count: nothing is drawn."""
    out = []
    for k in range(lines):
        pool, shape = SHAPES[k % len(SHAPES)]
        words = [w for w in ("give", "thing", "thank", "reply") if "{" + w + "}" in shape]
        sizes = [len(POOLS[pool].split()), len(POOLS[pool].split()) - 1] + [len(POOLS[w].split()) for w in words]
        total, at, picks = math.prod(sizes), 0, []
        at = k // len(SHAPES) * next(q for q in (7919, 104729, 1299709) if total % q) % total
        for size in sizes:
            picks.append(at % size)
            at //= size
        a, pool_ = picks[0], POOLS[pool].split()
        out.append(shape.format(a=pool_[a], b=pool_[(a + 1 + picks[1]) % len(pool_)], **{w: POOLS[w].split()[p] for w, p in zip(words, picks[2:])}))
    return "".join(out)


def orders(reps):
    """The school of orders as lines, in the order laid: see the module's words."""
    lines = []
    for alpha in ("abcdefghijklmnopqrstuvwxyz", "ABCDEFGHIJKLMNOPQRSTUVWXYZ"):
        for n in (3, 4):
            for sep in (" ", ", "):
                for down in (False, True):
                    a = alpha[::-1] if down else alpha
                    lines += [sep.join(a[s:s + n]) for s in range(len(a) - n + 1)]
    school, step = lines * reps, 7
    while len(school) % step == 0:
        step += 2
    return [school[i * step % len(school)] for i in range(len(school))]


def laid(world, school):
    """WORLD's lines (octets) with a school line after every so many of them."""
    data, out, k = world.split(b"\n"), [], 0
    every = max(1, len(data) // (len(school) + 1))
    for i, line in enumerate(data):
        out.append(line)
        if (i + 1) % every == 0 and k < len(school):
            out.append(school[k].encode())
            k += 1
    return b"\n".join(out)


WRITTEN_WORDS = ("prose", "word", "bind", "xbind", "xbind2")  # the kinds whose writes are words, read for runs of marks


def marks_run(written):
    """Whether a write falls into a run of marks: four or more marks with only spaces between them."""
    run = 0
    for c in written:
        if c.isalnum():
            run = 0
        elif not c.isspace():
            run += 1
            if run >= 4:
                return True
    return False


def starts(text, n, octets):
    """N sentence starts of TEXT, taken evenly, each with what the text wrote next for OCTETS octets."""
    found = list(re.finditer(r"(?<=[.?!] )([A-Z][a-z]+(?: [a-z]+){4}) (?=[a-z])", text))
    step = max(1, len(found) // max(n, 1))
    out = []
    for k, m in enumerate(found[::step][:n]):
        going = text[m.end():m.end() + octets]
        out.append(("world:%d" % k, escaped(m.group(0)), escaped(going)))
    return out


def escaped(s):
    return s.replace("\t", " ").replace("\\", "/").replace("\n", "\\n")


TOKEN = re.compile(rb"[A-Za-z0-9']+|[^A-Za-z0-9'\s]")


def counts(octets):
    """A write's tokens read for the gauge: tokens, pairs met again, marks, distinct, whether a run of marks."""
    tokens = TOKEN.findall(octets)
    seen, again = set(), 0
    for i in range(1, len(tokens)):
        again += (tokens[i - 1], tokens[i]) in seen
        seen.add((tokens[i - 1], tokens[i]))
    marks_ = sum(1 for t in tokens if not t[:1].isalnum() and t[:1] != b"'")
    return {"tokens": len(tokens), "again": again, "marks": marks_, "distinct": len(set(tokens)),
            "run": marks_run(octets.decode("utf-8", errors="replace"))}


def copied(writes, world_path):
    """One pass over the exact stream, including runs across file joins.
    The separator is outside the octet alphabet, even for a binary world."""
    paths = world_path if isinstance(world_path, (list, tuple)) else [world_path]
    release = []
    for w in writes:
        release.extend(w)
        release.append(256)
    a = ReleaseAutomaton(release)
    ms = a.matching_statistics(a.mark(chunk for path in paths for chunk in _chunks_of(path, 1 << 20)))
    out, at = [], 0
    for w in writes:
        out.append(max(ms[at:at + len(w)], default=0))
        at += len(w) + 1
    return out


def gauge(table, err_lines, world_path, measure=copied):
    """The gauge's lines: each free write beside the world's own going-on, then each kind's writes together."""
    cost, raw = {}, {}
    for line in err_lines:
        octets = re.match(r"gauge octets=(\S+) ([0-9a-f]*)$", line)
        if octets:
            raw[octets[1]] = bytes.fromhex(octets[2])
        m = re.match(r"gauge row=(\S+) her write millibits a letter=(\d+) of \d+(?:, the world's going-on=(\d+))?", line)
        if m:
            cost[m.group(1)] = (int(m.group(2)), int(m.group(3)) if m.group(3) else None)
    rows_ = [(label, w, r) for label, _, w, r in table if label.split(":")[0] in ("prose", "world")]
    worlds = [unescaped(r).encode("utf-8", errors="replace") for label, _, r in rows_ if label.startswith("world")]
    length = sorted(len(x) for x in worlds)[len(worlds) // 2] if worlds else 0
    hers, pixels = [], []
    for label, w, r in rows_:
        ref = unescaped(r).encode("utf-8", errors="replace")
        n = len(ref) if label.startswith("world") else length
        if label in raw:
            o = raw[label][:n]
            text = o.translate(None, bytes(range(8)))
            pixels.append(len(o) - len(text))
            hers.append(text)
            continue
        o = unescaped(w).encode("utf-8", errors="replace")[:n]
        pixels.append(o.count(b"\\0") + o.count(b"\\1"))  # a pixel she drew among letters, written \0 or \1: no token of words
        hers.append(o.replace(b"\\0", b"").replace(b"\\1", b""))
    run = measure(hers + worlds, world_path)
    lines, total = [], {}

    def said(c, cp, mb):
        t = max(c["tokens"], 1)
        return "millibits a letter=%s again=%d marks=%d distinct=%d permille of %d tokens, a run of marks=%d, copied=%d" % (
            "-" if mb is None else mb, c["again"] * 1000 // t, c["marks"] * 1000 // t, c["distinct"] * 1000 // t, c["tokens"],
            c["run"], cp)

    def add(name, c, cp, mb):
        t = total.setdefault(name, {"n": 0, "mb": [], "cp": [], "tokens": 0, "again": 0, "marks": 0, "distinct": 0, "run": 0})
        for k in ("tokens", "again", "marks", "distinct", "run"):
            t[k] += c[k]
        t["n"] += 1
        t["cp"].append(cp)
        if mb is not None:
            t["mb"].append(mb)

    j = len(hers)  # the world's going-on of each world row, after her writes in the one pass
    for i, (label, _, _) in enumerate(rows_):
        c, mb = counts(hers[i]), cost.get(label, (None, None))
        line = "gauge %s her: %s, pixels=%d" % (label, said(c, run[i], mb[0]), pixels[i])
        add("her " + label.split(":")[0], c, run[i], mb[0])
        total["her " + label.split(":")[0]]["pixels"] = total["her " + label.split(":")[0]].get("pixels", 0) + pixels[i]
        if label.startswith("world"):
            cw = counts(worlds[j - len(hers)])
            line += " | the world: %s" % said(cw, run[j], mb[1])
            add("the world's going-on", cw, run[j], mb[1])
            j += 1
        lines.append(line)
    for name, t in total.items():
        n = max(t["tokens"], 1)
        cp = sorted(t["cp"])
        mb = sorted(t["mb"])
        lines.append("gauge %s: writes=%d millibits a letter (middle)=%s again=%d marks=%d distinct=%d permille of %d tokens, runs of marks=%d, "
                     "copied (middle)=%d longest=%d, pixels among the letters=%d" % (
                         name, t["n"], mb[len(mb) // 2] if mb else "-", t["again"] * 1000 // n, t["marks"] * 1000 // n,
                         t["distinct"] * 1000 // n, t["tokens"], t["run"], cp[len(cp) // 2] if cp else 0, cp[-1] if cp else 0,
                         t.get("pixels", 0)))
    return lines


def read(table):
    kinds, order = {}, []
    for label, prompt, written, reference in table:
        kind = label.split(":")[0]
        if kind not in kinds:
            kinds[kind] = {"rows": 0, "exact": 0, "right": 0, "places": 0, "numeral": 0, "closed": 0, "broke": 0,
                           "world_closed": 0, "world_broke": 0, "marks_run": 0}
            order.append(kind)
        k, w, r = kinds[kind], unescaped(written), unescaped(reference)
        k["rows"] += 1
        k["exact"] += ends_there(w, r)
        k["right"] += sum(1 for i, c in enumerate(r) if i < len(w) and w[i] == c)
        k["places"] += len(r)
        k["numeral"] += w[:1].isdigit()
        stack = left_open(unescaped(prompt))
        did = marks(stack, w[:len(r)] if kind == "open" else w)
        k["closed"] += did == "closed"
        k["broke"] += did == "broke"
        k["world_closed"] += marks(stack, r) == "closed"
        k["world_broke"] += marks(stack, r) == "broke"
        k["marks_run"] += marks_run(w)
    return [(kind, kinds[kind]) for kind in order]


SUM_LINE = re.compile(rb"-?\d+ ?[-+*] ?-?\d+ ?= ?-?\d+|[a-z]+ (plus|minus|times) [a-z]+ equals [a-z ]+")
SENSE_NAMES = (b"0123456789", b"ABCDEFGHIJ")


def sittings(data):
    """A world's lines by kind: schools, written, spoken, prose, each in the world's order (see the module's words)."""
    kinds = {"schools": [], "written": [], "spoken": [], "prose": []}
    for line in data.split(b"\n")[:-1] if data.endswith(b"\n") else data.split(b"\n"):
        if SUM_LINE.fullmatch(line):
            kinds["schools"].append(line)
        elif len(line) > 2 and line[:1] == line[-1:] and any(line[:1] in names for names in SENSE_NAMES) and max(line[1:-1]) < 8:
            kinds["written" if line[:1] in SENSE_NAMES[0] else "spoken"].append(line)
        else:
            kinds["prose"].append(line)
    return kinds


def main(argv):
    if len(argv) == 2 and argv[0] == "make":
        with open(argv[1], "w", encoding="utf-8") as f:
            for label, prompt, reference in rows():
                f.write("%s\t%s\t%s\n" % (label, prompt, reference))
        return 0
    if len(argv) == 2 and argv[0] == "read":
        with open(argv[1], encoding="utf-8", errors="replace", newline="\n") as f:  # a row ends at a line feed alone: she may write a return
            table = [line.rstrip("\n").split("\t") for line in f if line.count("\t") == 3]
        for kind, k in read(table):
            extra = " numeral=%d" % k["numeral"] if kind in ("sum1", "sum2", "carry", "product", "count") or "seen" in kind else ""
            extra += " closed=%d broke=%d" % (k["closed"], k["broke"]) if kind in ("close", "quote", "block", "open") else ""
            extra += " world_closed=%d world_broke=%d" % (k["world_closed"], k["world_broke"]) if kind == "open" else ""
            extra += " marks_run=%d" % k["marks_run"] if kind in WRITTEN_WORDS else ""
            print("panel kind=%s rows=%d exact=%d place_permille=%d%s" % (kind, k["rows"], k["exact"], k["right"] * 1000 // k["places"], extra))
        return 0
    if len(argv) >= 3 and argv[0] == "writes":
        with open(argv[1], encoding="utf-8", errors="replace", newline="\n") as f:
            table = [line.rstrip("\n").split("\t") for line in f if line.count("\t") == 3]
        for label, prompt, written, _ in table:
            if label.split(":")[0] in argv[2:]:
                print("%s%s\t%s\t%s" % (label, " (a run of marks)" if marks_run(unescaped(written)) else "", prompt, written))
        return 0
    if len(argv) == 5 and argv[0] == "cut":
        with open(argv[1], "rb") as f:
            text = f.read()[int(argv[2]):].decode("utf-8", errors="replace")
        with open(argv[4], "w", encoding="utf-8") as f:
            for label, prompt, reference in cut(text[text.find("\n") + 1:], int(argv[3])):
                f.write("%s\t%s\t%s\n" % (label, prompt, reference))
        return 0
    if len(argv) in (4, 5, 7) and argv[0] == "school":
        world_text, rows_ = school(int(argv[1]), argv[4] if len(argv) > 4 else "+", *[int(x) for x in argv[5:7]])
        with open(argv[2], "w", encoding="utf-8") as f:
            f.write(world_text)
        with open(argv[3], "w", encoding="utf-8") as f:
            for label, prompt, reference in rows_:
                f.write("%s\t%s\t%s\n" % (label, prompt, reference))
        return 0
    if len(argv) == 3 and argv[0] == "openers":
        with open(argv[1], "rb") as f:
            out, n = openers(f.read())
        with open(argv[2], "wb") as f:
            f.write(out)
        print("relation lines %d" % n)
        return 0
    if len(argv) == 5 and argv[0] == "starts":
        with open(argv[1], "rb") as f:
            text = f.read().decode("utf-8", errors="replace")
        with open(argv[4], "w", encoding="utf-8") as f:
            for label, prompt, reference in starts(text, int(argv[2]), int(argv[3])):
                f.write("%s\t%s\t%s\n" % (label, prompt, reference))
        return 0
    if len(argv) >= 4 and argv[0] == "gauge":
        with open(argv[1], encoding="utf-8", errors="replace", newline="\n") as f:
            table = [line.rstrip("\n").split("\t") for line in f if line.count("\t") == 3]
        with open(argv[2], encoding="utf-8", errors="replace") as f:
            err_lines = f.readlines()
        for line in gauge(table, err_lines, argv[3:]):
            print(line)
        return 0
    if len(argv) == 4 and argv[0] == "orders":
        with open(argv[2], "rb") as f:
            world = f.read()
        with open(argv[3], "wb") as f:
            f.write(laid(world, orders(int(argv[1]))))
        return 0
    if len(argv) == 3 and argv[0] == "relations":
        with open(argv[2], "w", encoding="utf-8") as f:
            f.write(relations(int(argv[1])))
        return 0
    if len(argv) >= 4 and argv[0] == "mix":
        worlds = []
        for part in argv[3:]:
            path, octets = part.rsplit(":", 1)
            with open(path, "rb") as f:
                worlds.append(f.read(int(octets)))
        with open(argv[2], "wb") as f:
            f.write(mix(worlds, int(argv[1])))
        return 0
    if len(argv) == 3 and argv[0] == "sittings":
        with open(argv[1], "rb") as f:
            kinds = sittings(f.read())
        for kind, lines in kinds.items():
            with open("%s-%s.txt" % (argv[2], kind), "wb") as f:
                f.write(b"".join(line + b"\n" for line in lines))
            print("%s lines=%d octets=%d" % (kind, len(lines), sum(len(line) + 1 for line in lines)))
        return 0
    if len(argv) == 2 and argv[0] == "world":
        with open(argv[1], encoding="utf-8", errors="replace") as f:
            c = world(f.read())
        n = sum(c.values())
        print("panel world places=%d closed_permille=%d broke_permille=%d open_permille=%d"
              % (n, c["closed"] * 1000 // max(n, 1), c["broke"] * 1000 // max(n, 1), c["open"] * 1000 // max(n, 1)))
        return 0
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
