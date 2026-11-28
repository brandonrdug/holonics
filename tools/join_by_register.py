#!/usr/bin/env -S python3 -I
"""join_by_register.py ROWS JOIN [CONTROL]: a ruler (the lead, November 28; the review's step 3, its pass "no register's code rises").

JOIN and CONTROL are `read-face` outputs' `join.tsv` on the rows of ROWS (a line a compared place: row, place, her own code, the joined
code or `-`, on 2^(-20) bits). Each row's register is its label's first field (`books:448:0` is `books`). Prints, by register and over
all places, in nats a place: her own code and the joined code (her own where the join does not reach) under JOIN, the share of places
the join reaches, and with CONTROL the joined code under JOIN less her own under CONTROL, paired place by place, with its standard error
over rows. Outside the machine; floats at the exterior.
"""
import math
import sys
from collections import defaultdict

NATS = math.log(2) / (1 << 20)


def read(path):
    out = {}
    for line in open(path):
        r, t, h, j = line.rstrip('\n').split('\t')
        out[(int(r), int(t))] = (int(h), int(h) if j == '-' else int(j), j != '-')
    return out


def main():
    rows_f, join_f = sys.argv[1:3]
    control_f = sys.argv[3] if len(sys.argv) > 3 else None
    labels = [line.split('\t', 1)[0] for line in open(rows_f) if line.strip()]
    reg = [lab.split(':', 1)[0] for lab in labels]
    a = read(join_f)
    b = read(control_f) if control_f else None
    by = defaultdict(lambda: [0, 0.0, 0.0, 0, defaultdict(float), defaultdict(int)])
    for (r, t), (h, j, reached) in a.items():
        for k in (reg[r], 'all'):
            s = by[k]
            s[0] += 1
            s[1] += h * NATS
            s[2] += j * NATS
            s[3] += reached
            if b is not None and (r, t) in b:
                s[4][r] += (j - b[(r, t)][0]) * NATS
                s[5][r] += 1
    print(f"JOIN_BY_REGISTER join={join_f}" + (f" control={control_f}" if control_f else ""))
    for k in sorted(by, key=lambda k: (k == 'all', k)):
        n, h, j, reached, diff, cnt = by[k]
        line = f"JOIN_REGISTER {k} places={n} reached={reached / n:.3f} her_nats={h / n:.4f} joined_nats={j / n:.4f} join_less_her={(j - h) / n:+.4f}"
        if b is not None and cnt:
            per_row = [diff[r] / cnt[r] for r in cnt]
            m = sum(diff.values()) / sum(cnt.values())
            sd = math.sqrt(sum((x - sum(per_row) / len(per_row)) ** 2 for x in per_row) / max(len(per_row) - 1, 1))
            line += f" joined_less_control_her={m:+.4f} (±{sd / math.sqrt(len(per_row)):.4f}, {len(per_row)} rows)"
        print(line)


if __name__ == '__main__':
    main()
