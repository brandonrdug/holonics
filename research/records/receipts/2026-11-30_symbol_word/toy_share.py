# How much of a symbol's identity must stand on the shared word before a move carries: the planted learner of toy_word.py,
# the row a symbol presents being sqrt(1-s) of its private row beside sqrt(s) of its word.
import numpy as np, sys
sys.argv = [sys.argv[0]] + sys.argv[1:]
exec(open('toy_word.py').read().split("S_copy = dig + cap + brk")[0])
S_copy = dig + cap + brk; S_rev = dig + brk
out = {}
for seed in (3, 4, 5):
    rng = np.random.default_rng(seed)
    Ep = private()
    for rings in [(3, 5, 7), (5, 7, 9), (5, 7, 8, 9)]:
        Wd, keys = word(rings)
        for s in (0.0, 0.25, 0.5, 0.75, 0.9, 0.97, 1.0):
            E = np.hstack([np.sqrt(1 - s) * Ep, np.sqrt(s) * Wd])
            Mc = train(E, S_copy); Mr = train(E, S_rev)
            out.setdefault((rings, s), []).append((read(E, Mc, low), read(E, Mc, low, low), read(E, Mr, cap), read(E, Mr, cap, cap), read(E, Mr, S_rev)))
for (rings, s), v in out.items():
    v = np.array(v).mean(0)
    print(f'rings {str(rings):13s} word share {s:.2f}: copy to held lowercase {v[0]:.2f} (among letters {v[1]:.2f})   reverse to held capitals {v[2]:.2f} (among capitals {v[3]:.2f})   reverse on its shown {v[4]:.2f}')
