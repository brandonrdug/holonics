#!/usr/bin/env python3
"""gate_arm_read.py ROWS HEARD_TSV FACES_DIR STATE: the second face's budget as a trained state holds it, by place (a host ruler on one
saved state; nothing is trained).

HEARD_TSV is `read-reach ... heard:2:0` and FACES_DIR `read-reach ... faces:all` on STATE, a state that carries a `heard 2 0 shares`
block. The budget's share at a place is read two ways that must agree:
  by the law      l = (sum_i a_i r_i / 2^24 + b) / 2^16 bits, g = 2^l / (1 + 2^l), a and b the block's entries in STATE, r the place's read;
  from the face   g = <J - p, s - sigma p> / |s - sigma p|^2, J the engine's joined face, p her face from the place's own scores,
                  s the head's shares by symbol at 2^-24 and sigma their sum (J = (1 - g sigma) p + g s); read only where the two
                  faces part, |s - sigma p|^2 above 2^-6 (where they agree the join says nothing of its split).
Printed by kind and place (answer items, the spaces between, the line's end): places, the heard face's mean share of the budget (law,
face), the head's mean share on the reference, and the reference's mean share under her face and under the joined face; then
GUESS_LK9's (a), (b), (c) read off those means."""
import sys, collections
import numpy as np
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
gate = None; take = False
for line in open(sys.argv[4]):
    if take: gate = np.array(line.split(), dtype=np.float64); break
    if line.startswith('heard '): take = True; print('# block:', line.strip()[:80])
assert gate is not None, 'the state holds no heard block'
a, b = gate[:-1], gate[-1]
print(f"# the block's entries: bias {b / 65536:+.4f} bits; slopes {len(a)}, root mean square {np.sqrt((a ** 2).mean()) / 2.0**24:.5f}, largest {np.abs(a).max() / 2.0**24:.5f} (bits a unit of the read)")
keys = [tuple(map(int, l.split('\t')[:3])) for l in open(sys.argv[3] + '/faces.tsv')]
F = np.fromfile(sys.argv[3] + '/faces.i32', dtype='<i4').reshape(len(keys), -1) / 2.0**20; A = F.shape[1]
acc = collections.defaultdict(lambda: np.zeros(9)); order = []; worst = 0.0; rms = []
for i, line in enumerate(open(sys.argv[2])):
    f = line.rstrip('\n').split('\t'); r, place, own = int(f[0]), int(f[1]), int(f[2]); assert (r, place, own) == keys[i]
    kind, w, ans0 = rows[r][0].split(':'); ans0 = int(ans0); known = rows[r][1]
    if place < ans0: continue
    k = place - ans0; where = 'end' if place == len(known) else ('item' if k % 2 == 0 else 'space')
    z = np.array(f[5].split(' '), dtype=np.float64) / 65536.0; e = np.exp2(z - z.max()); p = e / e.sum()
    pi = np.zeros(A, dtype=object)
    for t in f[4].split(' '):
        if t: j, c, sh = t.split(':'); pi[int(c)] += int(sh)
    s = np.array([(int(v) + (1 << 38)) >> 39 for v in pi], dtype=np.float64) / 2.0**24; sg = s.sum()
    x = np.array(next(c for c in f[9:] if ' ' in c).split(' '), dtype=np.float64)
    l = (x @ a / 2.0**24 + b) / 65536.0; g_law = min(1.0 / (1.0 + 2.0 ** (-l)), 1 - 2.0**-16)
    J = 2.0 ** (-F[i]); d = s - sg * p; told = d @ d > 2.0**-6; g_face = float((J - p) @ d / (d @ d)) if told else float('nan')
    if told: worst = max(worst, abs(g_face - g_law))
    rms.append(np.sqrt((x ** 2).mean()) / 65536.0)
    key = (kind, where)
    if key not in order: order.append(key)
    acc[key] += np.array([1, g_law, g_face if told else 0.0, s[own], p[own], J[own], sg, l, 1.0 if told else 0.0])
print(f"# the two reads of the share differ by at most {worst:.5f} over the answering places where the two faces part (|s - sigma p|^2 above 2^-6; the face's read is the mean over those places, '-' where none); the read's words: root mean square {np.mean(rms):.3f}")
print("kind               place  places | heard share: law, face | logit bits | head on the reference | the reference's share: hers > joined | shares' sum")
M = {}
for key in order:
    c = acc[key]; n = c[0]; M[key] = c / n
    gf = f"{c[2]/c[8]:.3f}" if c[8] else "  -  "
    print(f"{key[0]:18s} {key[1]:5s} {int(n):6d} | {c[1]/n:.3f} {gf} ({int(c[8])}) | {c[7]/n:+7.2f} | {c[3]/n:.3f} | {c[4]/n:.3f} > {c[5]/n:.3f} | {c[6]/n:.3f}")
shown = [k for k in dict.fromkeys(k for k, _ in order) if 'lowercase' not in k]; never = [k for k in dict.fromkeys(k for k, _ in order) if 'lowercase' in k]
def m(kinds, where): return [M[(k, where)][1] for k in kinds if (k, where) in M]
print("GUESS_LK9 off these means (the heard face's share by the law):")
print("  (a) shown kinds, the line's end:", " ".join(f"{v:.3f}" for v in m(shown, 'end')), "(under 0.05 at 400 sections, under 0.10 at 200)")
print("  (b) shown kinds, answer items:", " ".join(f"{v:.3f}" for v in m(shown, 'item')), "(between 0.30 and 0.65 at 400)")
si = m(shown, 'item'); ni = m(never, 'item')
print("  (c) never-shown letters, items:", " ".join(f"{v:.3f}" for v in ni), f"beside the shown kinds' {min(si):.3f} to {max(si):.3f} (within 0.15); their line ends:", " ".join(f"{v:.3f}" for v in m(never, 'end')), "(under 0.05)")
