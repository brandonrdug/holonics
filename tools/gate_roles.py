#!/usr/bin/env -S python3 -I
"""gate_roles.py ROWS GATES_DIR CIRCLES: a ruler for the carry circles' gates by role (the lead, November 29). ROWS are the sentence panel's
held agree and tense records with their answers in the stream (label, known text with its context records, next); GATES_DIR is
`read-reach ... gates`' output (gates.tsv, gates.i32: each site's gate on every circle at the last tick, [place][2C] real parts then
imaginary on 2^-30). Each place of the held record is the head noun's, a word between it and the answer, ` = `, or the answer's; its
circles' |gamma| (1 passes the charge with no fade, 0 is set by the drive) is averaged by role, and the circles are counted that set at the
head (|gamma| under a half) while passing between (over 0.9): the lock's structure. One byte a place (the codec's alphabet of 257).
Outside the machine; the records are generated."""
import sys
import numpy as np

sys.path.insert(0, __file__.rsplit('/', 1)[0])
import sentence_score as ss

rows_path, gdir, circles = sys.argv[1], sys.argv[2], int(sys.argv[3])
rows = [l.rstrip('\n').split('\t') for l in open(rows_path)]
index = [l.split('\t') for l in open(f'{gdir}/gates.tsv').read().split('\n') if l]
raw = np.fromfile(f'{gdir}/gates.i32', dtype='<i4').astype(np.float64) / 2.0 ** 30
at = 0
roles = {r: [] for r in ('head', 'between', 'equals', 'answer')}
lock = np.zeros(circles)
count = 0
# [the run-time thread's gate law of November 29 23:03 UTC] the head's share of the charge at the answer's first place,
# pi_T(head) = sum over the head noun's places h of (1 - g_h) prod_(h<s<=T) g_s, with g = |gamma| at each place, a circle each
pis = {}
for (lab, known, _), (_, n) in zip(rows, index):
    n = int(n)
    g = raw[at:at + n * 2 * circles].reshape(n, 2 * circles)
    at += n * 2 * circles
    mag = np.hypot(g[:, :circles], g[:, circles:])
    text = known.replace('\\n', '\n')
    last = text.rsplit('\n', 1)[-1]
    start = len(text) - len(last)
    expr, ans = last.split(' = ', 1)
    words = expr.split(' ')
    if words[0] in ss.TIMES:
        off = len(words[0]) + 1
        words = words[1:]
    else:
        off = 0
    pos, heads = start + off, None
    spans = []
    for w in words:
        spans.append((pos, pos + len(w), w))
        pos += len(w) + 1
    head_i = next(i for i, (_, _, w) in enumerate(spans) if ss.number(w))
    hs, he, _ = spans[head_i]
    between = [p for (a, b, _) in spans[head_i + 1:] for p in range(a, b + 1)]
    eq = list(range(start + len(expr), start + len(expr) + 3))
    an = list(range(start + len(expr) + 3, min(start + len(last), n)))
    for name, places in (('head', range(hs, he)), ('between', between), ('equals', eq), ('answer', an)):
        for p in places:
            if p < n:
                roles[name].append(mag[p])
    T = start + len(expr) + 3
    if T < n:
        share = np.zeros(circles)
        for h in range(hs, he):
            share += (1 - mag[h]) * np.prod(mag[h + 1:T + 1], axis=0)
        span = len(spans) - head_i - 1
        pis.setdefault(min(span, 4), []).append(share)
    if between:
        lock += (mag[hs:he].mean(axis=0) < 0.5) & (mag[between].mean(axis=0) > 0.9)
        count += 1
for name, v in roles.items():
    if v:
        m = np.array(v)
        print(f'GATE_ROLE {gdir} {name} places={len(m)} mean_abs_gamma={m.mean():.3f} share_set={float((m < 0.5).mean()):.3f} share_pass={float((m > 0.9).mean()):.3f}')
for span, v in sorted(pis.items()):
    m = np.array(v)
    print(f'GATE_PI {gdir} span={span} records={len(m)} largest_over_circles_mean={m.max(axis=1).mean():.4f} largest_over_circles_max={m.max():.4f} '
          f'mean_over_circles={m.mean():.4f}')
print(f'GATE_LOCK {gdir} records_with_between={count} circles_set_at_head_and_passing_between_mean={lock.sum() / max(count, 1):.2f} of {circles}')
