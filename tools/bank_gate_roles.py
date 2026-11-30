#!/usr/bin/env -S python3 -I
"""bank_gate_roles.py ROWS DIR: a ruler for the unit bank's gates by role (the lead, November 29; the run-time thread's gate law of
23:03 UTC on the bank's clock). ROWS are sentence-world rows (`write-sentence-panel OUT N`, agree and tense); DIR is `read-face` on them
from a state whose level holds a unit bank (`bank.tsv`: each closed epoch's span, whether it spelled a word, and each circle's kept share
`g` on 2^-30). For every record, the epochs that hold the head noun's bytes are the head's, the epochs after them that close before the
epoch holding the answer's first place are between, and the answer's first place reads the charges after the epoch before its own. Per
circle: the share taken (`1 - g`) at the head's epochs and kept (`g`) between, and the head's share of the charge the answer reads,
`pi = sum over the head's epochs e of (1 - g_e) prod over the epochs after e, to the one before the answer's, of g`, by span (the words
between the head and the verb); and the count of circles that take at the head (over a half) while keeping between (over 0.9), the
lock's structure. Outside the machine; floats at the exterior. The records are generated."""
import sys
from collections import defaultdict

import numpy as np

sys.path.insert(0, __file__.rsplit('/', 1)[0])
import sentence_score as ss
import unit_bank_premise as ub

ONE = float(1 << 30)


def main():
    rows_path, d = sys.argv[1], sys.argv[2]
    recs, texts = ub.records(rows_path)
    epochs = defaultdict(list)
    for line in open(f'{d}/bank.tsv'):
        w = line.rstrip('\n').split('\t')
        epochs[int(w[0])].append((int(w[2]), int(w[3]), w[4] == '1', np.array([int(x) for x in w[5:]], dtype=float) / ONE))
    circles = len(next(iter(epochs.values()))[0][3])
    take_head, keep_between = [], []
    pis = defaultdict(list)
    lock = np.zeros(circles)
    with_between = 0
    for r, t, _ in recs:
        ep = epochs.get(r, [])
        text = texts[r]
        ls = text.rfind('\n', 0, t) + 1
        expr = text[ls:t - 3]
        words = expr.split(' ')
        off = len(words[0]) + 1 if words and words[0] in ss.TIMES else 0
        pos, head = ls + off, None
        spans = []
        for wd in words[1:] if off else words:
            spans.append((pos, pos + len(wd), wd))
            pos += len(wd) + 1
        hi = next((i for i, (_, _, wd) in enumerate(spans) if ss.number(wd)), None)
        if hi is None:
            continue
        hs, he, _ = spans[hi]
        e_star = next((i for i, (a, b, _, _) in enumerate(ep) if a <= t < b), None)
        if e_star is None or e_star == 0:
            continue
        read = e_star - 1
        head_e = [i for i, (a, b, _, _) in enumerate(ep) if a < he and b > hs and i <= read]
        if not head_e:
            continue
        between_e = list(range(head_e[-1] + 1, read + 1))
        for i in head_e:
            take_head.append(1 - ep[i][3])
        for i in between_e:
            keep_between.append(ep[i][3])
        share = np.zeros(circles)
        for i in head_e:
            prod = np.prod([ep[s][3] for s in range(i + 1, read + 1)], axis=0) if i < read else np.ones(circles)
            share += (1 - ep[i][3]) * prod
        span = len(spans) - hi - 1
        pis[min(span, 4)].append(share)
        if between_e:
            with_between += 1
            lock += (np.mean([1 - ep[i][3] for i in head_e], axis=0) > 0.5) & (np.mean([ep[i][3] for i in between_e], axis=0) > 0.9)
    th, kb = np.array(take_head), np.array(keep_between)
    print(f'BANK_GATE {d} circles={circles} take_at_head_mean=' + ','.join(f'{x:.3f}' for x in th.mean(axis=0))
          + ' keep_between_mean=' + ','.join(f'{x:.3f}' for x in kb.mean(axis=0)) + f' head_epochs={len(th)} between_epochs={len(kb)}')
    for span, v in sorted(pis.items()):
        m = np.array(v)
        print(f'BANK_PI {d} span={span} records={len(m)} head_share_by_circle=' + ','.join(f'{x:.4f}' for x in m.mean(axis=0)))
    print(f'BANK_LOCK {d} records_with_between={with_between} circles_taking_at_head_and_keeping_between_mean={lock.sum() / max(with_between, 1):.2f} of {circles}')


if __name__ == '__main__':
    main()
