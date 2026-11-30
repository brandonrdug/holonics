import numpy as np, sys
A, D = 257, 224
off = 3*258*224 + 3*(64*224) + 64 + 64 + 224 + 3*(1088*224) + 1088 + 1088 + 224 + 224*224
with open(sys.argv[1], 'rb') as f:
    f.readline(); head = f.readline(); buf = f.read(16_000_000)
toks = buf.split(None, off + A)[off:off + A]
c = np.array(toks, dtype=np.int64) / 65536.0
by = {int(b): k for k, b in enumerate(open('XB/CODEC').read().split('\n')[1].split())}
def show(tag, bs): 
    v = np.array([c[by[b]] for b in bs]); print(f'{tag:28s} n={len(v):3d} mean={v.mean():+.2f} min={v.min():+.2f} max={v.max():+.2f}')
show('digits', range(48, 58)); show('capitals', range(65, 91)); show('lowercase', range(97, 123)); show('opening brackets', [40, 91, 123])
show('control, never in a passage', [b for b in list(range(1, 9)) + [11, 12] + list(range(14, 19)) + list(range(20, 32))])
show('bytes 128..191', range(128, 192)); show('bytes 192..255', range(192, 256))
print('date', sys.argv[1])
