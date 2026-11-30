#!/usr/bin/env python3
"""The bank's joined code against her own, split by the kind of place (a ruler on the host; it reads, and writes nothing).

    python3 split_join.py ROWS READ [READ ...]

ROWS is the rows file the reads were made on: a name, a text whose records are `subject = verb` lines joined by a written `\\n`
and ending in `... = `, and the last record's answer, tab-separated. Each READ is a directory holding the engine's `join.tsv`
(row, place, her code, the joined code or `-`, on 2^(-20) bits) and `bank.tsv` (row, epoch, start, end, spelled, the circles' kept
shares) for those rows at one state.

A place is named by the record it stands in: the subject before its head noun closes (the head is the word before the first
preposition, or the subject's last word), the subject after it, the equals sign, and the verb's epochs (the space after the sign,
the verb and the line's end, with the last record's first answer symbol); and, inside the subject, by where it stands in its
closed epoch (first, last, between). For each kind: the count of reached places, her mean code, the joined code less hers a place
and summed (bits), the root mean square of that shift, and what a shift of that size would cost as scatter, (ln 2 / 2) of its mean
square.
"""
import collections
import math
import sys

UNIT = float(1 << 20)
PREPOSITIONS = {"near", "behind", "with", "under"}


def regions(text):
    """Each place's region in its record."""
    out, pos = {}, 0
    for rec in text.split("\n"):
        if " =" in rec:
            sub = rec.split(" =")[0]
            eq = pos + len(sub) + 1
            spans, at = [], pos
            for word in sub.split(" "):
                spans.append((at, at + len(word), word))
                at += len(word) + 1
            head = len(spans) - 1
            for i, (_, _, word) in enumerate(spans):
                if word in PREPOSITIONS:
                    head = i - 1
                    break
            head_end = spans[head][1]
            for p in range(pos, eq):
                out[p] = "subject, before its head closes" if p <= head_end else "subject, after its head"
            out[eq] = "equals sign"
            for p in range(eq + 1, pos + len(rec) + 1):
                out[p] = "verb's epochs"
        pos += len(rec) + 1
    return out


def read(rows, d):
    join = collections.defaultdict(dict)
    for line in open(d + "/join.tsv"):
        a = line.split("\t")
        join[int(a[0])][int(a[1])] = (int(a[2]), None if a[3].strip() == "-" else int(a[3]))
    epochs = collections.defaultdict(list)
    for line in open(d + "/bank.tsv"):
        a = line.split("\t")
        epochs[int(a[0])].append((int(a[2]), int(a[3])))
    table = collections.defaultdict(lambda: [0, 0.0, 0.0, 0.0])

    def add(key, her, joined):
        shift = (joined - her) / UNIT
        s = table[key]
        s[0] += 1
        s[1] += her / UNIT
        s[2] += shift
        s[3] += shift * shift

    for r, row in enumerate(rows):
        text = row[1].replace("\\n", "\n") + row[2]
        region = regions(text)
        last = max(join[r])
        for p, (her, joined) in join[r].items():
            if joined is None:
                continue
            add("1 all reached places", her, joined)
            add("2 " + region.get(p, "other"), her, joined)
            if p == last:
                add("3 the answer's first symbol", her, joined)
        for start, end in epochs[r]:
            for p in range(start, end):
                if p not in join[r] or join[r][p][1] is None or not region.get(p, "").startswith("subject"):
                    continue
                where = "first" if p == start else "last" if p == end - 1 else "between"
                add("4 subject, an epoch's " + where + " place", *join[r][p])
                add("5 " + region[p] + ", an epoch's " + where + " place", *join[r][p])
    print(d.rstrip("/").split("/")[-1])
    print("%-58s %6s %8s %9s %8s %7s %8s" % ("kind of place", "places", "her", "a place", "summed", "rms", "scatter"))
    for key in sorted(table):
        n, her, shift, square = table[key]
        print("%-58s %6d %8.4f %9.5f %8.1f %7.4f %8.5f" % (key[2:], n, her / n, shift / n, shift, math.sqrt(square / n), math.log(2) / 2 * square / n))
    print()


def main():
    rows = [line.rstrip("\n").split("\t") for line in open(sys.argv[1])]
    for d in sys.argv[2:]:
        read(rows, d)


if __name__ == "__main__":
    main()
