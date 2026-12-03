#!/usr/bin/env python3
"""Whether her read closes a word into a unit, or holds its letters as wheels that fade with depth (the prose premise).

usage: prose_read.py CODEC PARTS [PARTS ...]

PARTS is `read-kind-parts` output on a prose panel (per reference place: the row's label, the place's offset from the act's
first place, the written symbol, her face's codes on 2^-20 bits for every symbol, ..., her unit read at the place, last).
The read at a place is the one that writes that place, so it holds the places before it.

Two reads, each by slice (the label's second field):
  1. Her code of the written symbol by its place in a word: the first letter, the second, the third, the fourth and later, and
     the space that closes the word, for words of four letters or more. A reader that closes a word as a unit pays at its
     opening and little inside it.
  2. Presence by depth across a word's edge: a ridge read of the letter k places back (case folded; 26 letters), fitted on
     half the rows and read on the other half and back, split by whether that letter stands in the word being read (every
     place between it and the read is a letter) or in the word before it (exactly one run of spaces between). A reader of
     fading wheels loses a letter smoothly with depth whatever the edge; a reader that closes words keeps the word being read
     whole and folds the word before into a unit, so its presence steps at the edge. Beside each, the commonest class.
"""
import collections
import sys

import numpy as np

perm = [int(t) for t in open(sys.argv[1]).read().split("\n")[1].split()]
rows = collections.defaultdict(list)
for path in sys.argv[2:]:
    for line in open(path):
        w = line.rstrip("\n").split("\t")
        x = int(w[2])
        code = int(w[3].split()[x]) / 2.0**20
        rows[w[0]].append((int(w[1]), x, code, w[-1]))
labels = sorted(rows)
half = {l: i % 2 for i, l in enumerate(labels)}


def letter(c):
    return c.isalpha() and c.isascii()


# 1. her code by a letter's place in its word
prof = collections.defaultdict(list)
for lab in labels:
    pl = sorted(rows[lab])
    text = bytes(perm[x] for _, x, _, _ in pl).decode("latin1")
    sl = lab.split(":")[1]
    i = 0
    while i < len(text):
        if letter(text[i]) and (i == 0 or not letter(text[i - 1])):
            j = i
            while j < len(text) and letter(text[j]):
                j += 1
            if j - i >= 4 and j < len(text) and text[j] == " " and i > 0:
                for k in range(i, j):
                    prof[(sl, min(k - i, 3))].append(pl[k][2])
                prof[(sl, 4)].append(pl[j][2])
            i = j
        else:
            i += 1
names = ["first letter", "second", "third", "fourth and later", "the closing space"]
print("1. her code of the written symbol by its place in a word of four letters or more (bits; places)")
for sl in sorted({k[0] for k in prof}):
    print(f"  {sl:6s} " + "  ".join(f"{names[p]} {np.mean(prof[(sl, p)]):.2f} ({len(prof[(sl, p)])})" for p in range(5)))

# 2. presence by depth across a word's edge
recs = collections.defaultdict(list)  # (depth, side) -> [(label, read, letter class)]
for lab in labels:
    pl = sorted(rows[lab])
    text = bytes(perm[x] for _, x, _, _ in pl).decode("latin1")
    reads = None
    for i in range(1, len(text)):
        for k in range(1, 9):
            if i - k < 0 or not letter(text[i - k]):
                continue
            between = text[i - k + 1:i]
            if all(letter(c) for c in between) and letter(text[i - 1]):
                side = "same word"
            else:
                runs = "".join("a" if letter(c) else ("s" if c == " " else "o") for c in between)
                squeezed = "".join(ch for n, ch in enumerate(runs) if n == 0 or ch != runs[n - 1])
                if squeezed not in ("as", "sa", "asa", "s") or "o" in runs:
                    continue
                side = "word before"
            if reads is None:
                reads = {}
            if i not in reads:
                r = np.array(pl[i][3].split(), dtype=float)
                reads[i] = r / max(np.linalg.norm(r), 1e-12)
            recs[(k, side)].append((lab, reads[i], ord(text[i - k].lower()) - 97))
    reads = None


def ridge_share(items, lam=1.0):
    X = np.array([r for _, r, _ in items])
    y = np.array([c for _, _, c in items])
    h = np.array([half[l] for l, _, _ in items])
    Y = np.eye(26)[y]
    right = 0
    for fit in (0, 1):
        a, b = h == fit, h != fit
        if a.sum() < 50 or b.sum() < 50:
            return float("nan"), 0
        Xa = np.c_[X[a], np.ones(a.sum())]
        W = np.linalg.solve(Xa.T @ Xa + lam * np.eye(Xa.shape[1]), Xa.T @ Y[a])
        right += int((np.c_[X[b], np.ones(b.sum())] @ W).argmax(1).__eq__(y[b]).sum())
    return right / len(y), np.bincount(y, minlength=26).max() / len(y)


print("2. the letter k places back, read from her read (held share; commonest class; places)")
print(f"  {'k':>2s}  {'same word':>28s}  {'word before':>28s}")
for k in range(1, 9):
    cells = []
    for side in ("same word", "word before"):
        it = recs.get((k, side), [])
        if len(it) < 200:
            cells.append(f"{'—':>28s}")
            continue
        s, c = ridge_share(it)
        cells.append(f"{s:9.3f}  ({c:.3f}; {len(it):6d})")
    print(f"  {k:2d}  " + "  ".join(cells))
