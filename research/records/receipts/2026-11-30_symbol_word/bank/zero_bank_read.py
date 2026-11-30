# A state's text with the unit bank's readout R set to zero (R = 0: every face is her own, the bank's founding), for a host ruler.
# The bank stands last in the level's glue (line 7 of a learner's text): D0, D1 (p_i x w), A (C x w), l_b (C), R (alphabet x C w),
# a (C x alphabet), b (C), H (C x C w).   zero_bank_read.py STATE OUT [w=64] [alphabet=257]
import sys
src, dst = sys.argv[1], sys.argv[2]
w = int(sys.argv[3]) if len(sys.argv) > 3 else 64
a = int(sys.argv[4]) if len(sys.argv) > 4 else 257
C = 4
with open(src) as f, open(dst, 'w') as g:
    for n, line in enumerate(f, 1):
        if n == 4:
            t = line.split(); assert 'unitbank' in t and 'face' in t, line[:80]
            p = [int(t[t.index('face') + 1]), int(t[t.index('face') + 2])]
        if n == 7:
            t = line.split()
            blen = (p[0] + p[1]) * w + C * w + C + a * C * w + C * a + C + C * C * w
            base = len(t) - blen
            read = base + (p[0] + p[1]) * w + C * w + C
            r = [int(v) for v in t[read:read + a * C * w]]
            nz = sum(1 for v in r if v)
            print(f'glue {len(t)} bank {blen} base {base} R at {read} len {a * C * w} nonzero {nz} rms {(sum(v * v for v in r) / len(r)) ** 0.5:.0f} max {max(abs(v) for v in r)}', file=sys.stderr)
            # each symbol's row power, so the ruler's reader sees which symbols the readout holds
            rows = [(sum(v * v for v in r[x * C * w:(x + 1) * C * w]) / (C * w)) ** 0.5 for x in range(a)]
            open(dst + '.rowrms', 'w').write('\n'.join(f'{x}\t{v:.0f}' for x, v in enumerate(rows)) + '\n')
            t[read:read + a * C * w] = ['0'] * (a * C * w)
            line = ' '.join(t) + '\n'
        g.write(line)
