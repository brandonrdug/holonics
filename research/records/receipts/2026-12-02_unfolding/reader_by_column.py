import sys, random
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "tools"))
import unfold_world as U
from reader_on_chains import lags, DIG

def table(what, width, n=400, cheap=0.25, seed=3):
    r = random.Random(seed)
    cols = {}
    shown = None
    for _ in range(n):
        if what == "product":
            x, m = r.randrange(10 ** (width - 1), 10 ** width), r.randrange(2, 10)
            q, a = U.product_record(x, m); lines, ans = U.product_chain(x, m)
        else:
            x, y = r.randrange(10 ** (width - 1), 10 ** width), r.randrange(10 ** (width - 1), 10 ** width)
            q, a = U.sum_record(x, y); lines, ans = U.sum_chain(x, y)
        text = q + a
        start = len(q)
        for li, l in enumerate(lines + [ans]):
            start += 1  # the line feed
            for p in range(len(l) + (1 if li < len(lines) else 0)):
                i = start + p
                if i >= len(text):
                    break
                hs = lags(text, i, cheap)
                key = (li, p)
                c = cols.setdefault(key, [0, 0, 0, 0])
                c[0] += 1
                if not hs:
                    c[3] += 1
                else:
                    d, e, ch = max(hs, key=lambda h: h[1])
                    c[1 if ch == text[i] else 2] += 1
            start += len(l)
        if shown is None:
            shown = (q, lines, ans)
    q, lines, ans = shown
    print(what, "width", width, "| specimen:", q)
    for li, l in enumerate(lines + [ans]):
        row = []
        for p in range(len(l) + 1):
            c = cols.get((li, p))
            row.append("  . " if not c else f"{c[1] / c[0]:4.2f}")
        print(f"  {l:18s}", " ".join(row))

table("product", 5)
table("sum", 4)
