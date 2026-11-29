#!/usr/bin/env -S python3 -I
"""agree_binding.py PANEL FORMS_LOG: a ruler for the sentence world's agreement binding (the lead, November 29). From a `read-forms`
log on the sentence panel, the code of the first place of each `agree` and `tense` answer, parted by span (the words between the head
noun and the answer: 0, or 1 and more). Where she binds the head to its verb, span 0 falls under the rest; where she knows only the
answer's class, both fall alike (W142b's state + 100 sentence sections: 3.3 and 3.5 bits). Prints both means in bits and their gap.
Outside the machine; the panel is generated."""
import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import sentence_score as ss


def main():
    panel = {}
    for line in open(sys.argv[1]):
        label, known, ref = line.rstrip('\n').split('\t')
        panel[label] = known.split('\\n')[-1].rsplit(' = ', 1)[0]
    near, far = [], []
    for line in open(sys.argv[2]):
        if not line.startswith('FORMS_ROW'):
            continue
        d = dict(kv.split('=', 1) for kv in line.split()[1:] if '=' in kv)
        kind = d['label'].split(':')[1]
        if kind not in ('agree', 'tense'):
            continue
        first = int(d['by_place'].split(',')[0]) / 2 ** 20
        span = ss.cell(panel[d['label']])[0]
        (near if span == 0 else far).append(first)
    a, b = sum(near) / len(near), sum(far) / len(far)
    print(f'AGREE_BINDING span0={a:.3f} span1plus={b:.3f} gap={b - a:+.3f} rows={len(near)},{len(far)}')


if __name__ == '__main__':
    main()
