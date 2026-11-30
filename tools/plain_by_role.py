#!/usr/bin/env -S python3 -I
"""plain_by_role.py ROWS DIR [DIR ...]: her own code by role on sentence-world rows written as plain sentences (the lead, November 30;
the subject form's premise): each record `EXPRESSION ANSWER.` on its own line, its words before the head noun, the head noun, the words
after it, the answer word with its full stop, and the line feed; DIR is `read-face` on the rows (`join.tsv`: her code at each place on
2^-20 bits). Prints bits a place by role, and over every place. Outside the machine; floats at the exterior. The records are generated."""
import sys
from collections import defaultdict

sys.path.insert(0, __file__.rsplit('/', 1)[0])
import sentence_score as ss


def main():
    rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
    for d in sys.argv[2:]:
        code = defaultdict(dict)
        for l in open(f'{d}/join.tsv'):
            r, t, h, _ = l.rstrip('\n').split('\t')
            code[int(r)][int(t)] = int(h) / 2 ** 20
        by = defaultdict(lambda: [0, 0.0])
        for r, (_, known, nxt) in enumerate(rows):
            text = known.replace('\\n', '\n') + nxt.replace('\\n', '\n')[:1]
            pos = 0
            for line in text.split('\n'):
                words = line.split(' ')
                hi = next((i for i, w in enumerate(words) if ss.number(w)), None)
                p = pos
                for i, w in enumerate(words):
                    last = i == len(words) - 1 and w.endswith('.')
                    role = 'answer' if last else 'time' if i == 0 and w in ss.TIMES else 'before_head' if hi is not None and i < hi else 'head' if i == hi else 'after_head'
                    for k in range(p, p + len(w) + (0 if last else 1)):
                        if k in code[r]:
                            b = by[role]
                            b[0] += 1
                            b[1] += code[r][k]
                    p += len(w) + 1
                if pos + len(line) in code[r]:
                    b = by['line_feed']
                    b[0] += 1
                    b[1] += code[r][pos + len(line)]
                pos += len(line) + 1
        n = sum(v[0] for v in by.values())
        print(f'PLAIN_ROLE {d} all={sum(v[1] for v in by.values()) / n:.3f} places={n} | ' + ' '.join(f'{k}={v[1] / v[0]:.3f} ({v[0]})' for k, v in sorted(by.items())))


if __name__ == '__main__':
    main()
