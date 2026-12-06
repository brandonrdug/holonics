"""Her bits over each closed part of the panel's true continuations (the formal record of December 6, section 4l: a part is written
whole in 2^-B of writes, B her bits over the whole part on the true row; bits add along a part, the volumes 2^-B add across parts).

A part closes where the data closes it: an answer (past the line breaks before it) at its newline or the row's end, a line at its
newline, an image row with its end, an oscillator's cycle at its period, a sound's cycle at the true clip's own period (its
correlation's first peak). By kind: the parts, their median B, the count with B under one bit, the sum of 2^-B (the parts she would
write whole, expected), and the count she wrote whole (her write at the same places equal to the true part, octet for octet); and the
place of each part holding most of its B, by its offset in the part.

Usage: parts.py FIELD_DIR [FIELD_DIR ...]
"""
import collections
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from motion import kind_of, load, lvl, octets, period  # noqa: E402

ONE = 65536
ARITH = ('terrain:', 'world:')


def cuts(kind, label, tru, frm):
    """The closed parts of the continuation as (start, end) place ranges, end exclusive."""
    n = len(tru)
    out = []
    if kind.startswith('osc'):
        p = int(label.split(':')[-1].split('#')[0])
        for a in range(frm, n - p + 1, p):
            out.append((a, a + p))
        return out
    if kind == 'wave':
        lag, _ = period([lvl(tru[j]) for j in range(frm, n)])
        if not lag:
            return out
        for a in range(frm, n - lag + 1, lag):
            out.append((a, a + lag))
        return out
    if kind.startswith(ARITH):
        # an answer opens at its first octet past the line breaks before it and closes at its newline or at the row's end
        a = next((j for j in range(frm, n) if tru[j] != 0x0A), n)
        end = next((j + 1 for j in range(a, n) if tru[j] == 0x0A), n)
        return [(a, end)] if end > a else []
    a = frm
    for j in range(frm, n):
        if tru[j] == 0x0A:
            out.append((a, j + 1))
            a = j + 1
    return out


def read(d):
    ref, wri = load(d + '/reference.tsv'), load(d + '/written.tsv')
    by = collections.OrderedDict()
    for label, row in ref.items():
        kind = kind_of(label)
        kk = 'arithmetic' if kind.startswith(ARITH) else 'oscillators' if kind.startswith('osc') else kind
        frm = row[0][1]
        tru = octets(row)
        her = octets(wri[label]) if label in wri else []
        code = {p[0]: p[3] / ONE for p in row}
        e = by.setdefault(kk, {'parts': 0, 'B': [], 'under1': 0, 'vol': 0.0, 'whole': 0, 'peak': collections.Counter()})
        for a, b in cuts(kind, label, tru, frm):
            bs = [code.get(j, 0.0) for j in range(a, b)]
            B = sum(bs)
            e['parts'] += 1
            e['B'].append(B)
            e['under1'] += B < 1
            e['vol'] += 2 ** -B
            e['whole'] += len(her) >= b and her[a:b] == tru[a:b]
            pk = max(range(len(bs)), key=lambda i: bs[i])
            e['peak']['end' if pk == len(bs) - 1 else 'first' if pk == 0 else 'inside'] += 1
    return by


def main():
    for d in sys.argv[1:]:
        print('#', d)
        print('kind\tparts\tmedian B\tB<1\tsum 2^-B\twritten whole\tmost of B at (first/inside/end)')
        for k, e in read(d).items():
            if not e['parts']:
                continue
            bs = sorted(e['B'])
            pk = e['peak']
            print('%s\t%d\t%.1f\t%d\t%.2f\t%d\t%d/%d/%d' % (k, e['parts'], bs[len(bs) // 2], e['under1'], e['vol'], e['whole'],
                                                         pk['first'], pk['inside'], pk['end']))


if __name__ == '__main__':
    main()
