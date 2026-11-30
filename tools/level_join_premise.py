#!/usr/bin/env -S python3 -I
"""level_join_premise.py ROWS LEVEL_DIR FACE_DIR: two rulers for the level's join to her writes (the lead, November 29 23:20 UTC; the
run-time thread's news clock of 23:19 UTC). ROWS are sentence-world rows (`write-sentence-panel OUT N`, agree and tense); LEVEL_DIR is
`read-level` on them (each epoch's state after the level's last tick, `coarse.i32`, and each place's news, `level.tsv`); FACE_DIR is
`read-face` on them (the level's epochs as successor spans).

1. `JOIN`: on each row's held record alone (its prompt ends at the answer place, so nothing known stands after the read), a softmax
   readout of the verb from the level's state at the epoch holding the last known place, and from the last three epochs' states.
2. `NEWS_GATE`: the run-time thread's kept share on the clock of news. At every unit end a circle keeps `g = 2^(-n/tau)` of its charge
   and takes `1 - g` of the unit's drive, `n` the unit's news in bits (the sum over its places), `tau` = 4, 8, 16, 32 bits, one circle
   each; the drive is one random row of width 64 a spelled unit (the planted drive of unit_bank_premise.py); read at every record's first
   answer place, all 1,600 records. Beside it, the same circles with a fixed hazard a unit (1/2 to 1/16) for the control.
Each fits on the even rows, picks its ridge on rows 1 mod 4 and reads on rows 3 mod 4, in bits a record against the training prior.
Outside the machine; floats at the exterior. The records are generated.
"""
import sys

import numpy as np

sys.path.insert(0, __file__.rsplit('/', 1)[0])
import unit_bank_premise as ub

UNIT = float(1 << 20)


def fit_read(x, y, row, label):
    verbs = sorted(set(y))
    y = np.array([verbs.index(v) for v in y])
    row = np.array(row)
    fit, pick, held = row % 2 == 0, row % 4 == 1, row % 4 == 3
    mu, sd = x[fit].mean(axis=0), x[fit].std(axis=0) + 1e-12
    x = (x - mu) / sd
    k = len(verbs)
    counts = np.bincount(y[fit], minlength=k) + 1.0
    prior = -np.log2(counts[y[held]] / counts.sum()).mean()
    best = None
    for lam in (3.0, 1.0, 3e-1, 1e-1, 3e-2, 1e-2):
        w, b = ub.softmax_fit(x[fit], y[fit], k, lam)
        c = ub.code_bits(x[pick], y[pick], w, b)
        if best is None or c < best[0]:
            best = (c, lam, w, b)
    _, lam, w, b = best
    c = ub.code_bits(x[held], y[held], w, b)
    print(f'{label} records={len(y)} fit={int(fit.sum())} read={int(held.sum())} features={x.shape[1]} prior_bits={prior:.3f} '
          f'readout_bits={c:.3f} removed_bits={prior - c:.3f} ridge={lam:g}', flush=True)


def main():
    rows_path, ld, fd = sys.argv[1:4]
    lines = [l.rstrip('\n').split('\t') for l in open(f'{ld}/level.tsv')]
    width = int(open(f'{ld}/dims.tsv').read().split()[1])
    coarse = np.fromfile(f'{ld}/coarse.i32', dtype='<i4').astype(float) / 2.0 ** 16
    anchors, news, at = [], [], 0
    states = []
    for l in lines:
        a = [int(v) for v in l[2].split(',') if v]
        anchors.append(a)
        news.append(np.array([int(v) for v in l[3].split(",") if v], dtype=float) / UNIT)
        e = max(len(a), 1)
        states.append(coarse[at:at + e * width].reshape(e, width))
        at += e * width
    assert at == len(coarse), (at, len(coarse))
    recs, texts = ub.records(rows_path)
    # 1. the held records alone: the prompt ends at the answer place
    x1, x3, y, row = [], [], [], []
    for r, t, v in recs:
        if t != len(texts[r]):
            continue
        j = max(i for i, s in enumerate(anchors[r]) if s <= t - 1)
        st = states[r]
        x1.append(st[j])
        x3.append(np.concatenate([st[max(j - k, 0)] for k in range(3)]))
        y.append(v)
        row.append(r)
    fit_read(np.array(x1), y, row, f'JOIN {ld} last_epoch')
    fit_read(np.array(x3), y, row, f'JOIN {ld} last_three_epochs')
    # 2. the clock of news over the level's units, with a spelled drive
    by, _, _ = ub.units_of(fd, texts)
    spelled = sorted({sp for v in by.values() for _, _, sp in v})
    rng = np.random.default_rng(29)
    planted = {s: rng.normal(size=64) for s in spelled}
    taus = (4.0, 8.0, 16.0, 32.0)
    for kind in ('news', 'fixed'):
        x, yy, rr = [], [], []
        for r, t, v in recs:
            m = np.zeros((len(taus), 64))
            prev_end = None
            for e, _, sp in by.get(r, []):
                if e > t:
                    break
                s = e - len(sp)
                n = float(news[r][s:e].sum()) if kind == 'news' else None
                for o, tau in enumerate(taus):
                    g = 2.0 ** (-n / tau) if kind == 'news' else 1.0 - ub.HAZARDS[o]
                    m[o] = g * m[o] + (1.0 - g) * planted[sp]
            x.append(m.ravel())
            yy.append(v)
            rr.append(r)
        fit_read(np.array(x), yy, rr, f'NEWS_GATE {fd} {kind} taus={",".join(f"{t:g}" for t in taus) if kind == "news" else "hazards 1/2..1/16"}')
    nn = np.concatenate(news)
    print(f'NEWS_SCALE {ld} places={len(nn)} mean_bits={nn.mean():.3f} median={np.median(nn):.3f} p90={np.percentile(nn, 90):.3f}')


if __name__ == '__main__':
    main()
