#!/usr/bin/env -S python3 -I
"""charge_tells_place.py TOOLS ROWS DIR...: is what tells a sentence's head noun from a later noun present in the charges a gate
could read? For every noun's epoch before a record's first answer place (the head's epochs, and the epochs of nouns after it), each
circle's charge before that epoch is rebuilt as its shares of the closed units behind it (the stick-breaking form, from bank.tsv's
kept shares; a unit is its epoch's text), and the label head (+1) or later (-1) is read from it by least squares with a ridge,
fitted on the even records and read on the odd: from the noun's own word alone (what a gate of the unit's content holds), with the
gate's own circle's charge, and with every circle's. Printed: the share of the label's power each read removes on the odd records,
the share of nouns it places on the right side, and the mean distance between the two kinds' charges (the operand's size: a row
grows as it, and its read as its square). The ruler's proof: the same read of a planted label, the charge's share of one unit kind
over a threshold. A ruler; floats at the exterior. The records are generated."""
import sys
from collections import defaultdict
import numpy as np
sys.path.insert(0, sys.argv[1])
import sentence_score as ss
import unit_bank_premise as ub
ONE = float(1 << 30)
recs, texts = ub.records(sys.argv[2])

def fit(Xa, ya, Xb, yb, lam=1e-2):
    mu = Xa.mean(0); A = Xa - mu; B = Xb - mu
    m = ya.mean()
    w = np.linalg.solve(A.T @ A + lam * len(A) * np.eye(A.shape[1]), A.T @ (ya - m))
    p = B @ w + m
    return 1 - ((yb - p) ** 2).sum() / ((yb - yb.mean()) ** 2).sum(), float(np.mean(np.sign(p) == np.sign(yb)))

for d in sys.argv[3:]:
    epochs = defaultdict(list)
    for line in open(f'{d}/bank.tsv'):
        w = line.rstrip('\n').split('\t')
        epochs[int(w[0])].append((int(w[2]), int(w[3]), w[4] == '1', [int(x) / ONE for x in w[5:]]))
    C = len(next(iter(epochs.values()))[0][3])
    vocab = {}
    rows = []  # (record, label, word index, [C] dicts of shares)
    seen = set()
    for r, t, _ in recs:
        if r in seen:
            continue
        ep = epochs.get(r, []); text = texts[r]
        ls = text.rfind('\n', 0, t) + 1; expr = text[ls:t - 3]; words = expr.split(' ')
        off = len(words[0]) + 1 if words and words[0] in ss.TIMES else 0
        pos = ls + off; spans = []
        for wd in words[1:] if off else words:
            spans.append((pos, pos + len(wd), wd)); pos += len(wd) + 1
        nouns = [(a, b) for a, b, wd in spans if ss.number(wd)]
        if not nouns:
            continue
        e_star = next((i for i, (a, b, _, _) in enumerate(ep) if a <= t < b), None)
        if e_star is None or e_star == 0:
            continue
        seen.add(r)
        comp = [defaultdict(float) for _ in range(C)]
        for i, (a, b, sp, g) in enumerate(ep[:e_star]):
            unit = text[a:b]
            k = vocab.setdefault(unit, len(vocab))
            which = next((j for j, (na, nb) in enumerate(nouns) if a < nb and b > na), None)
            if which is not None and a >= ls:
                rows.append((r, 1.0 if which == 0 else -1.0, k, [dict(c) for c in comp]))
            if sp:
                for c in range(C):
                    for u in comp[c]:
                        comp[c][u] *= g[c]
                    comp[c][k] += 1 - g[c]
    V = len(vocab)
    y = np.array([row[1] for row in rows]); even = np.array([row[0] % 2 == 0 for row in rows])
    own = np.zeros((len(rows), V))
    for n, row in enumerate(rows):
        own[n, row[2]] = 1
    def charge(circles):
        X = np.zeros((len(rows), len(circles) * V))
        for n, row in enumerate(rows):
            for j, c in enumerate(circles):
                for u, s in row[3][c].items():
                    X[n, j * V + u] = s
        return X
    name = d.rstrip('/').rsplit('/', 1)[-1]
    print(f'CHARGE_TELLS_PLACE {name} nouns={len(rows)} head={int((y > 0).sum())} later={int((y < 0).sum())} units={V} circles={C}')
    base = fit(own[even], y[even], own[~even], y[~even])
    print(f'  the word alone: removes {base[0]:.3f} of the label, places {base[1]:.3f}')
    for label, circles in [(f'circle {c}', [c]) for c in range(C)] + [('every circle', list(range(C)))]:
        Q = charge(circles)
        X = np.hstack([own, Q])
        got = fit(X[even], y[even], X[~even], y[~even])
        gap = np.linalg.norm(Q[y > 0].mean(0) - Q[y < 0].mean(0))
        held = Q.sum(1).mean() / len(circles)
        # the planted label: the charge's share of its commonest unit kind, over its median
        top = int(np.argmax(Q.mean(0))); planted = np.where(Q[:, top] > np.median(Q[:, top]), 1.0, -1.0)
        proof = fit(X[even], planted[even], X[~even], planted[~even])
        print(f'  with the charge of {label}: removes {got[0]:.3f}, places {got[1]:.3f}; the two kinds stand {gap:.3f} apart (a charge holds {held:.3f} of a unit); planted: removes {proof[0]:.3f}, places {proof[1]:.3f}')
