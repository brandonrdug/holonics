import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0] + '/../../../../tools')
import numpy as np
import unit_bank_premise as ub
import sentence_score as ss
recs, texts = ub.records(sys.argv[1])
# word-cut units: each word (with its trailing space) closes at its last byte; its identity the spelled word
by = {}
for r, t in enumerate(texts):
    seq, pos = [], 0
    for line in t.split('\n'):
        for w in line.split(' '):
            if w:
                seq.append((pos + len(w), 1 if ss.number(w) else 0, w))
            pos += len(w) + 1
    by[r] = seq
words = sorted({w for v in by.values() for _, _, w in v})
rng = np.random.default_rng(29)
planted = {w: rng.normal(size=64) for w in words}
ub.read(recs, by, lambda e: planted[e[2]], 'words_fixed_hazards_planted64')
# a gate that sets at a record's first noun and passes every later unit: the moment is the head's row
def head_moments(seq, t, drive):
    m, set_ = np.zeros(64), False
    line_start = 0
    for e, noun, w in seq:
        if e > t:
            break
        if w == '=' or '\n' in w:
            pass
    return m
recs2 = []
xs = []
for r, t, v in recs:
    # the record's line: its first noun, from the text
    text = texts[r]
    ls = text.rfind('\n', 0, t) + 1
    expr = text[ls:t - 3]
    head = next(w for w in expr.split(' ') if ss.number(w))
    xs.append(planted[head])
x = np.array(xs)
verbs = sorted({v for _, _, v in recs}); y = np.array([verbs.index(v) for _, _, v in recs]); row = np.array([r for r, _, _ in recs])
fit, held = row % 2 == 0, row % 4 == 3
times = np.array([1.0 if texts[r][texts[r].rfind('\n', 0, t) + 1:t].split(' ')[0] in ss.TIMES else 0.0 for r, t, _ in recs])
past = np.array([1.0 if texts[r][texts[r].rfind('\n', 0, t) + 1:t].split(' ')[0] in ('yesterday', 'before') else 0.0 for r, t, _ in recs])
for label, feats in (('head_gate_planted64', x), ('head_gate_planted64_with_time_word', np.hstack([x, times[:, None], past[:, None]]))):
    mu, sd = feats[fit].mean(0), feats[fit].std(0) + 1e-12
    f = (feats - mu) / sd
    k = len(verbs); counts = np.bincount(y[fit], minlength=k) + 1.0
    prior = -np.log2(counts[y[held]] / counts.sum()).mean()
    w, b = ub.softmax_fit(f[fit], y[fit], k, 1e-2)
    c = ub.code_bits(f[held], y[held], w, b)
    print(f'BANK_CEILING {label} prior_bits={prior:.3f} readout_bits={c:.3f} removed_bits={prior - c:.3f}')
