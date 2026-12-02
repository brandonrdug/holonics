"""The copy reader's held lags on the reference's own unfolded chains (a host ruler, no state of hers).

At an open place i, a held lag d is a hypothesis where the places back from i-1 agree with the places d before them
(a disagreement ends the run), as `FoveaRows::lags_of` gathers them with no span; its evidence is the sum of the agreeing
places' codes. Here a digit's code is log2(10) bits and any other symbol's is CHEAP bits (her face's own codes are not read).
Each place of the answer is classed by what stands above it: a strand's digit, the head's own symbols, the head's results.
"""
import math, random, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "tools"))
import unfold_world as U

DIG = math.log2(10)

def code(ch, cheap):
    return DIG if ch.isdigit() else cheap

def lags(text, i, cheap):
    out = []
    for d in range(1, i):
        e, k = 0.0, 1
        while k + d <= i and text[i - k] == text[i - k - d]:
            e += code(text[i - k], cheap)
            k += 1
        if k > 1:
            out.append((d, e, text[i - d]))
    return out

def kinds(question, lines, answer):
    """Each answer place's kind, by the form: 'strand' a digit of X', Y' or D copied from the line above, 'head' the
    head's own symbols (operators, the multiplier, spaces), 'result' the carry and the settled digit, 'feed' a line feed,
    'answer' the last line."""
    out = []
    prev = None
    for l in lines:
        out.append("feed")
        w = l.split(" ")
        # products and quotients: X * m + c D ; strands: X op Y op c D
        marks = []
        if len(w) == 5 or (len(w) == 4):  # product line may have empty D -> 'X * m + c ' has trailing empty word
            pass
        pos = 0
        fields = []
        for j, word in enumerate(w):
            fields.append((pos, pos + len(word), j))
            pos += len(word) + 1
        nw = len(w)
        carry_j = nw - 2
        for p in range(len(l)):
            f = next(((a, b, j) for a, b, j in fields if a <= p < b), None)
            if f is None:
                marks.append("head")  # a space
                continue
            a, b, j = f
            word = w[j]
            if j == carry_j:
                marks.append("result")
            elif j == nw - 1:
                marks.append("result" if p == a else "strand")
            elif word.isdigit() and j in (0,) :
                marks.append("strand")
            elif word.isdigit() and nw == 6 and j == 2:
                marks.append("strand")
            else:
                marks.append("head")
        out.extend(marks)
    out.append("feed")
    out.extend(["answer"] * len(answer))
    return out

def read(records, cheap):
    tally = {}
    for q, a, ks in records:
        text = q + a
        for off, kind in enumerate(ks):
            i = len(q) + off
            hs = lags(text, i, cheap)
            t = tally.setdefault(kind, [0, 0, 0, 0, 0.0])
            t[0] += 1
            if not hs:
                t[3] += 1
                continue
            d, e, c = max(hs, key=lambda h: h[1])
            if c == text[i]:
                t[1] += 1
            else:
                t[2] += 1
                t[4] += e
    return tally

def draw(n, seed, what):
    r = random.Random(seed)
    recs = []
    for _ in range(n):
        if what == "product":
            x, m = r.randrange(1000, 100000), r.randrange(2, 10)
            q, a = U.product_record(x, m)
            lines, ans = U.product_chain(x, m)
        elif what == "quotient":
            x, m = r.randrange(1000, 100000), r.randrange(2, 10)
            q, a = U.quotient_record(x, m)
            lines, ans = U.quotient_chain(x, m)
        else:
            x, y = r.randrange(100, 100000), r.randrange(100, 100000)
            sign = 1 if what == "sum" else -1
            if sign < 0 and x < y:
                x, y = y, x
            q, a = U.sum_record(x, y, sign)
            lines, ans = U.sum_chain(x, y, sign)
        ks = kinds(q, lines, ans)
        assert len(ks) == len(a), (q, a, ks)
        recs.append((q, a, ks))
    return recs

if __name__ == "__main__":
    for what in ("product", "quotient", "sum", "difference"):
        recs = draw(400, 7, what)
        for cheap in (0.25, DIG):
            t = read(recs, cheap)
            print(f"{what} cheap={cheap:.2f}")
            for kind in ("strand", "head", "result", "feed", "answer"):
                n, same, other, none, e = t.get(kind, [0, 0, 0, 0, 0.0])
                if n:
                    print(f"  {kind:7s} places {n:6d}  top lag reads the reference {same/n:.3f}  another symbol {other/n:.3f} (mean evidence {e/max(other,1):5.1f} bits)  no lag {none/n:.3f}")
