#!/usr/bin/env python3
"""What the text itself holds at a word's start, by the words before it (a ruler; the lead, December 4): word counts from her store's own
documents (DOCS_*, the slices she trains on: books, web, science, theory, 12 MB each, words as runs of letters), and at each target of
hear_build.py (a word start in the held rows) the cross-entropy of the target word's first letter given no word, the word before, the
two before, and the three before (Witten-Bell backoff from each to the one below, marginalized to the first letter), in bits. Beside her
code at the same places (her original read, hear_L74). usage: text_words.py STORE PROBES TABLE TENS"""
import sys, re, collections, numpy as np
st, pf, table, tens = sys.argv[1:5]
def unesc(s):
    out = []; i = 0
    while i < len(s):
        if s[i] == "\\" and i + 1 < len(s) and s[i + 1] in "nt\\": out.append({"n": "\n", "t": "\t", "\\": "\\"}[s[i + 1]]); i += 2
        else: out.append(s[i]); i += 1
    return "".join(out)
text = {}
for l in open(table):
    lab, k, n = l.rstrip("\n").split("\t"); text[lab] = unesc(k + n)
code = {}
for l in open(f"{tens}/rows.tsv"):
    lab, p, t, s, pl, c = l.rstrip("\n").split("\t")
    if t == "3" and lab.endswith("#orig"): code[(lab[:-5], int(p))] = int(c) / 2**20
targets = []
for l in open(pf):
    lab, t, name, *_ = l.rstrip("\n").split("\t")
    if name != "prev": continue
    s = text[lab]; t = int(t); before = re.findall(r"[A-Za-z]+", s[:t])
    targets.append((lab, t, s[t], tuple(before[-3:])))
need = [set(), set(), set()]
for lab, t, c, b in targets:
    for k in (1, 2, 3):
        if len(b) >= k: need[k - 1].add(b[-k:])
cnt = [collections.defaultdict(lambda: [0, set(), collections.Counter()]) for _ in range(3)]
first0 = collections.Counter()
for sl in ("books", "web", "science", "theory"):
    raw = open(f"{st}/DOCS_{sl}.bin", "rb").read(12_000_000).decode("latin-1")
    ws = re.findall(r"[A-Za-z]+", raw)
    for i, w in enumerate(ws):
        first0[w[0]] += 1
        for k in (1, 2, 3):
            if i >= k:
                ctx = tuple(ws[i - k:i])
                if ctx in need[k - 1]:
                    e = cnt[k - 1][ctx]; e[0] += 1; e[1].add(w); e[2][w[0]] += 1
    print(f"counted {sl}: {len(ws)} words", flush=True)
tot0 = sum(first0.values()); A = len(first0) + 1
rows = []
for lab, t, c, b in targets:
    p = (first0[c] + 0.5) / (tot0 + 0.5 * A); ps = [p]
    for k in (1, 2, 3):
        if len(b) >= k and b[-k:] in cnt[k - 1]:
            n, ws, fl = cnt[k - 1][b[-k:]]; T = len(ws); p = (fl[c] + T * p) / (n + T)
        ps.append(p)
    rows.append([code.get((lab, t), np.nan)] + [-np.log2(x) for x in ps])
a = np.array(rows); a = a[~np.isnan(a[:, 0])]
print(f"targets {len(a)} (word starts in held books, web, science, theory rows); bits at the word's first letter:")
print(f"  her code {a[:,0].mean():.3f}")
for k, name in enumerate(("no word before", "the word before", "two words before", "three words before")):
    print(f"  the text, {name:20s} {a[:,k+1].mean():.3f}")
print(f"  what the word two before adds in the text: {a[:,2].mean() - a[:,3].mean():+.3f} bits (her: +0.079 by swapping it); the word before: {a[:,1].mean() - a[:,2].mean():+.3f} (her: +0.685)")
