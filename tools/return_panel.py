#!/usr/bin/env python3
"""Test the live-port receiver. Only symbols cross stdin. A test answer never crosses it.

python3 tools/return_panel.py build/transport [additional-panel.tsv]
"""
import collections
import itertools
from pathlib import Path
import subprocess
import sys

import logic_panel

# Order on either side carries no pairing information.
OPEN, CLOSE = ("pebble", "tower", "fan"), ("reed", "pear", "mist")
VERBS = ("gave", "sent", "received", "took")
ASK = ("source", "destination")


def relations(varied=False):
    # A walk through all 2048 rows. Every verb and question occurs with each first name.
    for i in range(2048):
        j = i*7177 % 2048
        a, v, q = (j//8) % 32, j % 4, (j//4) % 2
        names = [f"n{a}", f"n{(a+1+j//256) % 32}"]
        prefix = [f"u{(j//3)%8}", f"o{j%8}", ","] if j % 5 < 3 else []
        filler = [f"var{(i//5)%8}"] * (i % 3) if varied else []
        yield prefix + [names[0], VERBS[v], names[1]] + filler + [".", ASK[q], names[q ^ (v//2)]]


def shells():
    for depth in (1, 2, 3):
        for w in itertools.product(range(3), repeat=depth):
            yield [OPEN[i] for i in w] + [CLOSE[i] for i in reversed(w)]


def questions():
    for i in range(1024):
        a, v, q = (i//8) % 32, i % 4, (i//4) % 2
        names = [f"new{a}", f"new{(a+1+i//256) % 32}"]
        pre = [f"first{(i//8)%8}", f"next{(i//64)%8}", ","]
        post = [".", ASK[q]]
        y = names[q ^ (v//2)]
        flat = pre + [names[0], VERBS[v], names[1]]
        yield "flat", flat + post, y
        yield "swap", pre + [names[1], VERBS[v], names[0]] + post, names[1 ^ q ^ (v//2)]
        # This interpolation is intentionally not a return. A row of unfamiliar
        # intervening words can tie for an antecedent. Keep the failure visible.
        yield "gap", flat + [f"gap{j}" for j in range(1+(i//8) % 8)] + post, y
        # These two subjects were never nested during training. A misleading relation
        # inside the interrupted outer one includes names, a verb and its own query.
        w = [(i//8 + k*k + k//3) % 3 for k in range(4+(i//8) % 29)]
        inside = [f"other{i}", VERBS[3-v], f"third{i}", ".", ASK[1-q]]
        block = [OPEN[k] for k in w]+inside+[CLOSE[k] for k in reversed(w)]
        cut = len(flat) - 1 - ((i//8) % 2)
        yield "interrupted", flat[:cut] + block + flat[cut:] + post, y


def closures():
    # The harness knows the word it laid. It sends the unannotated prefix to both arms.
    for start in range(12):
        w = [(i*i+i//3+start+i*start//5) % 3 for i in range(64)]
        path = [OPEN[j] for j in w]
        for i, j in enumerate(reversed(w)):
            yield "after-close" if i else "deep", path.copy(), CLOSE[j]
            path.append(CLOSE[j])
        yield "returned", path, None


def read_words(text):
    # Here the experiment boundary is a word or punctuation, as in the stream control.
    return text.replace(".", " . ").replace(",", " , ").split()


def school():
    text = logic_panel.openers(logic_panel.relations(2048).encode())[0]
    for line in text.decode().splitlines():
        yield read_words(line)


def book(extra):
    for name, x, y in logic_panel.rows():
        if name.startswith("bind:"):
            yield "bind", read_words(x), y
    if extra:
        for line in Path(extra).read_text(errors="replace").splitlines():
            parts = line.split("\t")
            name = parts[0].split(":")[0]
            if name in {"xfresh", "xbind2", "xbind3"}:
                yield name, read_words(parts[1]), parts[-1]


def test(binary, teach, ask, verbose=False, mode=None):
    ids, rows, key = {}, [], []

    def put(row, query):
        values = [ids.setdefault(word, len(ids)) for word in row]
        rows.append(("0 " if query else "") + " ".join(map(str, [len(row), *values])))

    for row in teach:
        put(row, False)
    for name, row, expected in ask:
        put(row, True)
        key.append((name, row, expected))
    names = [None, *ids]
    command = [binary, "stream"] + ([mode] if mode else [])
    proc = subprocess.run(command, input="\n".join(rows)+"\n", check=True, text=True, capture_output=True)
    tally = collections.defaultdict(collections.Counter)
    for (name, row, y), result in zip(key, proc.stdout.splitlines(), strict=True):
        said, blind, flat, end, last = [names[int(x)] for x in result.split()]
        if name in ("after-close", "deep", "returned"):
            said, blind, flat = end, end, last
        stats = tally[name]
        stats.update(right=int(said == y), pooled=int(blind == y), unreduced=int(flat == y), silent=int(said is None), n=1)
        if verbose:
            print(" ".join(row), "->", said or "-", "wanted", y)
    for name, v in tally.items():
        pooled = "-" if name in ("after-close", "deep", "returned") else v["pooled"]
        print(name, f'{v["right"]}/{v["n"]}', 'pooled', pooled, 'unreduced', v["unreduced"], 'silent', v["silent"])
    return tally


def main(argv):
    binary, *tsv = argv
    for vary in (False, True):
        print("varied" if vary else "fixed")
        test(binary, itertools.chain(relations(vary), shells()), itertools.chain(questions(), closures()))
    test(binary, school(), book(tsv[0] if tsv else None), True)


if __name__ == "__main__":
    main(sys.argv[1:])
