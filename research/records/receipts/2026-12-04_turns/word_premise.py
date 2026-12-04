#!/usr/bin/env python3
"""What a word held whole would give her (a ruler, floats; the lead, December 4): at every place of the store's held rows, her code (the
card's read-strand-tension at line L's step 74, last tick) beside three counting models fitted on the rows of even index and read on the
odd ones (Witten-Bell backoff, each to the one below it):
  letters at hand   the last three symbols, backing off to two, one, none;
  the word so far   the letters since the word began (a word: a run of letters), backing off to the letters at hand;
  and the word before  the previous word and the word so far, backing off to the word so far.
Her read holds a bag of the last 2.4 letters and a space wipes it (the record of December 3, §6); the gap between the letters at hand and
the word so far is what a store that held a word's letters in their order could give, at most, on this little data. Read by a letter's
place in its word and by slice. usage: word_premise.py TENS TABLE"""
import sys, collections, numpy as np
tens, table = sys.argv[1], sys.argv[2]
def unesc(s):
    out = []; i = 0
    while i < len(s):
        if s[i] == "\\" and i + 1 < len(s) and s[i + 1] in "nt\\": out.append({"n": "\n", "t": "\t", "\\": "\\"}[s[i + 1]]); i += 2
        else: out.append(s[i]); i += 1
    return "".join(out)
text = {}   # the reader's places are the bytes of the unescaped text (checked: its spaces fall on the text's spaces at every place)
for l in open(table):
    lab, known, nxt = l.rstrip("\n").split("\t"); text[lab] = unesc(known + nxt).encode().decode("latin-1")
code = {}
for l in open(f"{tens}/rows.tsv"):
    lab, p, t, s, pl, c = l.rstrip("\n").split("\t")
    if t == "3": code[(lab, int(p))] = int(c) / 2**20
labs = sorted(text); half = {lab: i % 2 for i, lab in enumerate(labs)}
def isletter(ch): return ch.isascii() and ch.isalpha()
# per place: history pieces
recs = []
for lab in labs:
    s = text[lab]
    prev_word, word = "", ""
    for p, ch in enumerate(s):
        if (lab, p) in code:
            recs.append((lab, p, ch, s[max(0, p - 3):p], word, prev_word, code[(lab, p)]))
        if isletter(ch): word += ch
        else:
            if word: prev_word = word
            word = ""
print(f"places with her code: {len(recs)} of {sum(len(v) for v in text.values())}")
class WB:
    def __init__(self): self.c = collections.defaultdict(collections.Counter)
    def add(self, h, ch): self.c[h][ch] += 1
    def p(self, h, ch, lower):
        cnt = self.c.get(h)
        if not cnt: return lower
        n = sum(cnt.values()); t = len(cnt); return (cnt[ch] + t * lower) / (n + t)
V = len(set(ch for r in recs for ch in r[2])) + 1
m3 = [WB() for _ in range(4)]; mw = WB(); mpw = WB()
for lab, p, ch, h3, word, pw, c in recs:
    if half[lab]: continue
    for k in range(4): m3[k].add(h3[len(h3) - k:] if k else "", ch)
    if word: mw.add(word, ch); mpw.add((pw, word), ch)
    else: mpw.add((pw, ""), ch)
rows = []
for lab, p, ch, h3, word, pw, c in recs:
    if not half[lab]: continue
    pr = 1 / V
    for k in range(4): pr = m3[k].p(h3[len(h3) - k:] if k else "", ch, pr)
    pa = pr
    pwd = mw.p(word, ch, pa) if word else pa
    ppw = mpw.p((pw, word), ch, pwd)
    sl = lab.split(":")[1]
    k = len(word) if word else 0
    kind = "letter" if isletter(ch) else ("end" if word else "other")
    rows.append((sl, k, kind, c, -np.log2(pa), -np.log2(pwd), -np.log2(ppw)))
def show(name, sel):
    r = [x for x in rows if sel(x)]
    if not r: return
    a = np.array([x[3:] for x in r])
    print(f"  {name:34s} {len(r):6d}   her {a[:,0].mean():.3f}   at hand {a[:,1].mean():.3f}   word so far {a[:,2].mean():.3f}   and word before {a[:,3].mean():.3f}")
print("bits a place, held rows (odd index):          places  her code  letters at hand  word so far  with the word before")
for k in range(0, 9):
    show(f"letter {k} of a word" if k < 8 else "letter 8 and on", lambda x, k=k: x[2] == "letter" and (x[1] == k if k < 8 else x[1] >= 8))
show("the symbol ending a word", lambda x: x[2] == "end")
show("other (spaces, signs after a non-letter)", lambda x: x[2] == "other")
for sl in sorted(set(x[0] for x in rows)):
    print(f"{sl}:")
    show("  letters 0-1 of a word", lambda x, sl=sl: x[0] == sl and x[2] == "letter" and x[1] <= 1)
    show("  letters 2 and on", lambda x, sl=sl: x[0] == sl and x[2] == "letter" and x[1] >= 2)
    show("  word endings", lambda x, sl=sl: x[0] == sl and x[2] == "end")
# A word's first letter read with no context at all: the frequencies of word-initial letters on the even rows (one count a slice),
# read on the odd rows, beside her code there.
fl = collections.defaultdict(collections.Counter)
for lab, p, ch, h3, word, pw, c in recs:
    if not half[lab] and isletter(ch) and not word: fl[lab.split(":")[1]][ch] += 1
print("a word's first letter: her code against the slice's word-initial letter frequencies alone (no context)")
for sl in sorted(fl):
    tot = sum(fl[sl].values()); al = len(fl[sl]) + 1
    ours, theirs = [], []
    for lab, p, ch, h3, word, pw, c in recs:
        if half[lab] and lab.split(":")[1] == sl and isletter(ch) and not word:
            ours.append(c); theirs.append(-np.log2((fl[sl][ch] + 0.5) / (tot + 0.5 * al)))
    print(f"  {sl:9s} places {len(ours):5d}   her {np.mean(ours):.3f}   frequencies alone {np.mean(theirs):.3f}")
