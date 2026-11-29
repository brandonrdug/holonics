#!/usr/bin/env -S python3 -I
"""unit_bank_premise.py ROWS DIR: a ruler for the unit bank's premise (the run-time thread's build of November 29 23:04 UTC: circles that
tick only at the level's unit ends, frictions an octave apart, driven by each held unit's own rows `w(u) = W0[r0(u)] + W1[r1(u)]`).

ROWS are sentence-world rows (`write-sentence-panel OUT N`, its agree and tense rows: three context records with their answers, then a
held record whose answer is the row's next text); DIR is `read-face` on them from a saved state, with `units.tsv` (each held unit's rows
and the escape's lane, as `read-face` writes them from e5sk on). The level's own epochs are the units: each compared epoch's successor span
in `face.tsv`, held (its index) or escaped. At each record's first answer place (the place after ` = `) the bank's four moments are read,
`m_o <- (1 - h_o) m_o + h_o w(u)` at every unit that closed before it, `h_o = 1/2, 1/4, 1/8, 1/16` a unit, and a softmax readout of the
answer's first word (the verb) is fitted from them: on the even rows, its ridge chosen on rows 1 mod 4, read on rows 3 mod 4. Printed: the
verb's code under the prior and under the readout in bits a record, and the bits the readout removes, for three drives on the same epochs
and clock: the state's rows (`rows`); a planted drive, one random row of the same width for every spelled unit (`planted`, the ruler's
control: what the clock carries when units are told apart at that width); and one-hot spelled identity (`ideal`). Then the noun forms
that stand as one held unit, the effective rank of their rows (singular values over a hundredth of the largest) and their least pairwise
angle. Outside the machine; floats at the exterior. The records are generated.
"""
import sys
from collections import defaultdict

import numpy as np

sys.path.insert(0, __file__.rsplit('/', 1)[0])
import sentence_score as ss

HAZARDS = (0.5, 0.25, 0.125, 0.0625)
NOUNS = sorted(set(ss.SINGULAR) | set(ss.PLURAL))


def records(rows_path):
    """(row, first answer place, the verb) for every record of every row."""
    out = []
    for r, line in enumerate(open(rows_path, encoding='utf-8')):
        _, known, nxt = line.rstrip('\n').split('\t')
        text = known.replace('\\n', '\n')
        start = 0
        lines = text.split('\n')
        for k, l in enumerate(lines):
            if ' = ' in l:
                expr, ans = l.split(' = ', 1)
                if k == len(lines) - 1:
                    ans = nxt.replace('\\n', '\n')
                verb = ans.split('\n')[0].split(' ')[0]
                if verb:
                    out.append((r, start + len(expr) + 3, verb))
            start += len(l) + 1
    return out, [l.rstrip('\n').split('\t')[1].replace('\\n', '\n') for l in open(rows_path, encoding='utf-8')]


def units_of(d, texts):
    """Each row's closed units, (end, held index or -1, spelled text), by end."""
    by = defaultdict(list)
    for line in open(f'{d}/face.tsv'):
        r, _, u, _, s, e = line.rstrip('\n').split('\t')
        r, s, e = int(r), int(s), int(e)
        by[r].append((e, -1 if u == '-' else int(u), texts[r][s:e]))
    for v in by.values():
        v.sort()
    rows, esc = {}, None
    for line in open(f'{d}/units.tsv'):
        w = line.rstrip('\n').split('\t')
        vec = np.array([int(x) for x in w[4:]], dtype=float)
        if w[0] == 'esc':
            esc = vec
        else:
            rows[int(w[0])] = vec
    return by, rows, esc


def moments(seq, t, drive):
    d = len(drive(seq[0])) if seq else 1
    m = np.zeros((len(HAZARDS), d))
    for e, u, sp in seq:
        if e > t:
            break
        x = drive((e, u, sp))
        for o, h in enumerate(HAZARDS):
            m[o] = (1 - h) * m[o] + h * x
    return m.ravel()


def softmax_fit(x, y, k, lam, steps=1500):
    n, f = x.shape
    w = np.zeros((f, k))
    b = np.zeros(k)
    mw, vw, mb, vb = np.zeros_like(w), np.zeros_like(w), np.zeros_like(b), np.zeros_like(b)
    onehot = np.eye(k)[y]
    for t in range(1, steps + 1):
        z = x @ w + b
        z -= z.max(axis=1, keepdims=True)
        p = np.exp(z)
        p /= p.sum(axis=1, keepdims=True)
        gz = (p - onehot) / n
        gw, gb = x.T @ gz + lam * w, gz.sum(axis=0)
        for g, m_, v_, which in ((gw, mw, vw, 'w'), (gb, mb, vb, 'b')):
            m_ *= 0.9
            m_ += 0.1 * g
            v_ *= 0.999
            v_ += 0.001 * g * g
            step = 0.05 * (m_ / (1 - 0.9 ** t)) / (np.sqrt(v_ / (1 - 0.999 ** t)) + 1e-8)
            if which == 'w':
                w -= step
            else:
                b -= step
    return w, b


def code_bits(x, y, w, b):
    z = x @ w + b
    z -= z.max(axis=1, keepdims=True)
    lp = z - np.log(np.exp(z).sum(axis=1, keepdims=True))
    return float(-lp[np.arange(len(y)), y].mean() / np.log(2))


def read(recs, by, drive, label):
    verbs = sorted({v for _, _, v in recs})
    k = len(verbs)
    x = np.array([moments(by.get(r, []), t, drive) for r, t, _ in recs])
    y = np.array([verbs.index(v) for _, _, v in recs])
    row = np.array([r for r, _, _ in recs])
    fit, pick, held = row % 2 == 0, row % 4 == 1, row % 4 == 3
    mu, sd = x[fit].mean(axis=0), x[fit].std(axis=0) + 1e-12
    x = (x - mu) / sd
    counts = np.bincount(y[fit], minlength=k) + 1.0
    prior = -np.log2(counts[y[held]] / counts.sum()).mean()
    best = None
    for lam in (3.0, 1.0, 3e-1, 1e-1, 3e-2, 1e-2, 3e-3):
        w, b = softmax_fit(x[fit], y[fit], k, lam)
        c = code_bits(x[pick], y[pick], w, b)
        if best is None or c < best[0]:
            best = (c, lam, w, b)
    _, lam, w, b = best
    c = code_bits(x[held], y[held], w, b)
    print(f'BANK_PREMISE {label} records={len(recs)} fit={int(fit.sum())} read={int(held.sum())} verbs={k} features={x.shape[1]} '
          f'prior_bits={prior:.3f} readout_bits={c:.3f} removed_bits={prior - c:.3f} ridge={lam:g}', flush=True)


def main():
    rows_path, d = sys.argv[1], sys.argv[2]
    recs, texts = records(rows_path)
    by, rows, esc = units_of(d, texts)
    width = len(esc)
    spelled = sorted({sp for v in by.values() for _, _, sp in v})
    rng = np.random.default_rng(29)
    planted = {s: rng.normal(size=width) for s in spelled}
    ident = {s: i for i, s in enumerate(spelled)}
    held_share = np.mean([u >= 0 for v in by.values() for _, u, _ in v])
    print(f'BANK_UNITS {d} width={width} units_listed={len(rows)} epochs={sum(len(v) for v in by.values())} held_share={held_share:.3f} '
          f'spelled={len(spelled)}', flush=True)
    read(recs, by, lambda e: rows[e[1]] if e[1] >= 0 else esc, 'rows')
    read(recs, by, lambda e: planted[e[2]], 'planted')
    read(recs, by, lambda e: np.eye(len(spelled))[ident[e[2]]], 'ideal')
    # the noun forms that stand as one held unit, and what their rows tell apart
    noun_rows = {}
    for v in by.values():
        for _, u, sp in v:
            if u >= 0 and sp.strip() in NOUNS:
                noun_rows.setdefault(sp.strip(), rows[u])
    if noun_rows:
        m = np.array(list(noun_rows.values()))
        s = np.linalg.svd(m, compute_uv=False)
        rank = int((s > s[0] / 100).sum())
        nm = m / (np.linalg.norm(m, axis=1, keepdims=True) + 1e-12)
        cos = nm @ nm.T
        np.fill_diagonal(cos, -1)
        print(f'BANK_NOUNS held_as_one_unit={len(noun_rows)} of {len(NOUNS)} rank={rank} of {min(m.shape)} '
              f'largest_cosine={cos.max():.3f} forms={",".join(sorted(noun_rows))}')
    else:
        print(f'BANK_NOUNS held_as_one_unit=0 of {len(NOUNS)}')
    common = defaultdict(int)
    for v in by.values():
        for _, u, sp in v:
            common[(sp, u >= 0)] += 1
    print('BANK_COMMON ' + ' '.join(f'{sp!r}{"" if h else "(esc)"}:{n}' for (sp, h), n in sorted(common.items(), key=lambda kv: -kv[1])[:30]))


if __name__ == '__main__':
    main()
