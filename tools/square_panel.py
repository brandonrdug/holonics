#!/usr/bin/env -S python3 -I
"""A ruler on the host: do her own writes close the squares that should commute?

Usage: python3 tools/square_panel.py first OUT.tsv [SEED]
       python3 tools/square_panel.py second FIRST_FORMS_WRITTEN OUT.tsv
       python3 tools/square_panel.py read FIRST_FORMS_WRITTEN SECOND_FORMS_WRITTEN
       python3 tools/square_panel.py subs FIRST_FORMS_WRITTEN SECOND_FORMS_WRITTEN

`first` writes a forms table for `athena ... write-next` (`label<TAB>prompt<TAB>reference`, a newline written `\\n`): for each drawn
list of items (capitals or digits, three to six of them) a copy and a reversal of it (`copy X = `, `reverse X = `); and for each drawn
list of four digits its whole sum and the sums of its two halves, in the code panel's form (`>>> sum([a, b, c, d])\\n`).

`second` reads her writes of the first table (`label<TAB>prompt<TAB>written<TAB>reference`) and writes the second step of each square
from her own first lines: the reversal of what she copied (`reverse W = `), the copy of what she reversed (`copy V = `), and the sum of
her two half sums in the cross world's form (`a + b = `).

`subs` prints the substitution table over every move's write against the world's answer on both paths (the first step's copies and
reversals and the second step's), where the write's span has the answer's length: the share of items written as another symbol, and the
pairs (expected → written) that carry it. Its off-diagonal mass is the move's map on symbols read directly (a move that serves every set
is the identity on them; the formal thread's note of December 1 23:24 UTC), and the pairs it couples show which neighbours the map reads
alike. `read` prints, for each square, how often her two paths close on the same first line (her own consistency, whatever the world says),
and how often each path agrees with the world's answer: copy then reverse against reverse then copy, and a joined list's sum against
its halves' sums added.

Why (the formal thread's answer of December 1 20:57 UTC, the record HER_FACETS… §6.9): per-place teacher-forced code sees only what is
exact at each place; whether her writes close on one meaning is read by squares that should commute, written by her on both paths. It
is a ruler on a terrain it draws itself; it reads no state and refuses nothing. Its rows are drawn by `random.Random(SEED)` alone.
"""
import random
import sys

CAPITALS = "ABCDEFGHIJKLMNOPQRSTUVWXYZ"
DIGITS = "0123456789"


def first(out, seed):
    rng = random.Random(seed)
    rows = []
    for k in range(48):
        symbols = CAPITALS if k % 2 == 0 else DIGITS
        items = [rng.choice(symbols) for _ in range(rng.randint(3, 6))]
        x = " ".join(items)
        rows.append((f"square:copy:{k}", f"copy {x} = ", x))
        rows.append((f"square:reverse:{k}", f"reverse {x} = ", " ".join(reversed(items))))
    for k in range(48):
        a, b, c, d = (rng.randint(0, 9) for _ in range(4))
        rows.append((f"square:sumall:{k}", f">>> sum([{a}, {b}, {c}, {d}])\\n", str(a + b + c + d)))
        rows.append((f"square:sumleft:{k}", f">>> sum([{a}, {b}])\\n", str(a + b)))
        rows.append((f"square:sumright:{k}", f">>> sum([{c}, {d}])\\n", str(c + d)))
    with open(out, "w") as f:
        for r in rows:
            f.write("\t".join(r) + "\n")


def forms(path):
    out = {}
    for line in open(path):
        w = line.rstrip("\n").split("\t")
        if len(w) >= 4:
            out[w[0]] = (w[1], w[2].split("\\n")[0].strip(), w[3])
    return out


def second(first_written, out):
    got = forms(first_written)
    rows = []
    for label, (_, write, ref) in got.items():
        kind, k = label.split(":")[1], label.split(":")[2]
        if kind == "copy":
            rows.append((f"square:copyrev:{k}", f"reverse {write} = ", " ".join(reversed(ref.split(" ")))))
        elif kind == "reverse":
            rows.append((f"square:revcopy:{k}", f"copy {write} = ", ref))
        elif kind == "sumleft":
            right = got.get(f"square:sumright:{k}")
            if right is not None:
                total = int(ref) + int(right[2])
                rows.append((f"square:sumadd:{k}", f"{write} + {right[1]} = ", str(total)))
    with open(out, "w") as f:
        for r in rows:
            f.write("\t".join(r) + "\n")


def read(first_written, second_written):
    a, b = forms(first_written), forms(second_written)
    n = close = world1 = world2 = 0
    for key in [k for k in b if k.split(":")[1] == "copyrev"]:
        k = key.split(":")[2]
        other = b.get(f"square:revcopy:{k}")
        if other is None:
            continue
        n += 1
        close += b[key][1] == other[1]
        world1 += b[key][1] == b[key][2]
        world2 += other[1] == other[2]
    print(f"SQUARE copy-reverse squares={n} close={close} copy_then_reverse_world={world1} reverse_then_copy_world={world2}")
    n = close = whole = parts = 0
    for key in [k for k in b if k.split(":")[1] == "sumadd"]:
        k = key.split(":")[2]
        joined = a.get(f"square:sumall:{k}")
        if joined is None:
            continue
        n += 1
        close += b[key][1] == joined[1]
        whole += joined[1] == joined[2]
        parts += b[key][1] == b[key][2]
    print(f"SQUARE sum squares={n} close={close} joined_sum_world={whole} halves_added_world={parts}")


def subs(first_written, second_written):
    pairs = {}
    n = off = 0
    for path in (first_written, second_written):
        for label, (_, write, ref) in forms(path).items():
            if label.split(":")[1] not in ("copy", "reverse", "copyrev", "revcopy"):
                continue
            w, r = write.split(" "), ref.split(" ")
            if len(w) != len(r):
                continue
            for x, y in zip(r, w):
                n += 1
                if x != y:
                    off += 1
                    pairs[(x, y)] = pairs.get((x, y), 0) + 1
    top = sorted(pairs.items(), key=lambda kv: -kv[1])[:12]
    print(f"SUBS items={n} substituted={off} pairs={len(pairs)} top=" + " ".join(f"{x}>{y}:{c}" for (x, y), c in top))


def main(argv):
    if len(argv) >= 2 and argv[0] == "first":
        first(argv[1], int(argv[2]) if len(argv) > 2 else 1201)
    elif len(argv) == 3 and argv[0] == "second":
        second(argv[1], argv[2])
    elif len(argv) == 3 and argv[0] == "read":
        read(argv[1], argv[2])
    elif len(argv) == 3 and argv[0] == "subs":
        subs(argv[1], argv[2])
    else:
        print(__doc__)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
