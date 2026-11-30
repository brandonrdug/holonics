#!/usr/bin/env python3
"""heard_forms.py ROWS HEARD_TSV [GAINS]: three paths of one head's row set on her face (a host ruler).

ROWS is read-reach's table of whole lines (`copy g k h = g k h`), HEARD_TSV the `heard:TICK:HEAD` word's output
(`row place class beta sources logits rows value out`). At each answer item's place the face is p(a) ~ 2^(z_a); a path
adds gamma * K[a] to every class's score. gamma is set so that the path gives G bits, on the mean over the set's places,
to the pairing with the symbol the place answers with. For each set and path it prints, at each G, the mean share the
face then gives the reference symbol, its other case, another symbol of that other case, another symbol of its own case
and the line's end, and the share of the row on the source item. Where the ruler prints a tenth column, the place's gate on the
heard rows, the set's line also holds the gate's mean (in units of one, the heard row added as itself), the bits the term as it
stands gives the answered symbol, and the bits a gate of one would; `G` then counts bits added by hand on top of the state's own term.
"""
import sys, math, collections

rows_path, heard_path = sys.argv[1], sys.argv[2]
GAINS = [float(g) for g in sys.argv[3].split(',')] if len(sys.argv) > 3 else [0, 2, 4, 8, 12, 16, 24, 32, 48]
CLS = lambda ch: ord(ch) - 28
LOW = [CLS(c) for c in 'abcdefghijklmnopqrstuvwxyz']
CAP = [CLS(c) for c in 'ABCDEFGHIJKLMNOPQRSTUVWXYZ']
DIG = [CLS(c) for c in '0123456789']
END = None  # the line's end is the class the row's last place holds

rows = []
for line in open(rows_path):
    label, known, nxt = line.rstrip('\n').split('\t')
    rows.append((label, known))

# answer places of each row: place -> (set label, k, source site, reference char)
want = {}
for r, (label, known) in enumerate(rows):
    kind_set = label.split(':')[0]           # copy-lowercase
    kind = kind_set.split('-')[0]
    head, _, tail = known.partition(' = ')
    items = head.split(' ')[1:]
    first = len(kind) + 1
    ans0 = len(head) + 3
    answers = tail.split(' ')
    for k, ch in enumerate(answers):
        src = k if kind == 'copy' else len(items) - 1 - k
        want[(r, ans0 + 2 * k)] = (kind_set, k, first + 2 * src, ch)

acc = collections.defaultdict(list)
for line in open(heard_path):
    head = line[:24].split('\t')
    key = (int(head[0]), int(head[1]))
    if key not in want:
        continue
    f = line.rstrip('\n').split('\t')
    kind_set, k, src, ch = want[key]
    assert int(f[2]) == CLS(ch), (key, f[2], ch)
    share = 0.0
    for s in f[4].split(' '):
        j, c, p = s.split(':')
        if int(j) == src:
            share = int(p) / 2.0**63
    z = [int(x) / 65536.0 for x in f[5].split(' ')]
    forms = {name: [float(int(x)) for x in f[6 + i].split(' ')] for i, name in enumerate(('rows', 'value', 'out'))}
    gate = (next((int(x) for x in f[9:] if ' ' not in x), 0) / 65536.0)   # the place's gate: the one figure after the paths' lists (the place's read, a list, stands beside it)
    acc[kind_set].append((k, CLS(ch), share, z, forms, gate))

def groups(ref):
    if ref in LOW:
        return ref - 32, [c for c in CAP if c != ref - 32], [c for c in LOW if c != ref]
    if ref in CAP:
        return ref + 32, [c for c in LOW if c != ref + 32], [c for c in CAP if c != ref]
    return None, [], [c for c in DIG if c != ref]

def shares(z, ref):
    top = max(z)
    w = [2.0 ** (x - top) for x in z]
    tot = sum(w)
    twin, other_case, own_case = groups(ref)
    return (w[ref] / tot, (w[twin] / tot) if twin is not None else 0.0, sum(w[c] for c in other_case) / tot, sum(w[c] for c in own_case) / tot)

for kind_set in sorted(acc):
    items = acc[kind_set]
    n = len(items)
    own_rows = sum(i[4]['rows'][i[1]] for i in items) / n
    gate_bits = sum(i[5] * i[4]['rows'][i[1]] for i in items) / n / 2.0**32   # what the term as it stands gives the answered symbol
    print(f"SET {kind_set} places={n} source_share={sum(i[2] for i in items) / n:.3f} gate_mean={sum(i[5] for i in items) / n:.4f} gate_bits_on_answered={gate_bits:.2f} unit_gate_bits={own_rows / 2.0**32:.2f}")
    for name in ('rows', 'value', 'out'):
        own = sum(i[4][name][i[1]] for i in items) / n
        # the path's pairing with the other case and with the rest, as ratios to the reference's own
        ratio_twin, ratio_other, spread = [], [], []
        for k, ref, share, z, forms, _gate in items:
            K = forms[name]
            twin, other_case, own_case = groups(ref)
            if twin is not None and K[ref] != 0:
                ratio_twin.append(K[twin] / K[ref])
            rest = [K[c] / K[ref] for c in other_case + own_case] if K[ref] != 0 else []
            if rest:
                ratio_other.append(sum(rest) / len(rest))
                spread.append(max(rest))
        mean = lambda v: sum(v) / len(v) if v else float('nan')
        pos = sum(1 for i in items if i[4][name][i[1]] > 0) / n
        print(f"  PATH {name} own_pairing_mean={own:.4g} own_positive={pos:.3f} twin_over_own={mean(ratio_twin):.3f} rest_over_own={mean(ratio_other):.3f} largest_rest_over_own={mean(spread):.3f}")
        for G in GAINS:
            gamma = G / own if own != 0 else 0.0
            tot = [0.0] * 4
            for k, ref, share, z, forms, _gate in items:
                K = forms[name]
                s = shares([x + gamma * y for x, y in zip(z, K)], ref)
                tot = [a + b for a, b in zip(tot, s)]
            print(f"    G={G:g} reference={tot[0] / n:.3f} other_case={tot[1] / n:.3f} another_of_other_case={tot[2] / n:.3f} another_of_own_case={tot[3] / n:.3f}")
