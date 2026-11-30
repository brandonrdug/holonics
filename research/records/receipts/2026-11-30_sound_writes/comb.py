"""Where a head points on held speech: its shares by distance against the voice's own period. A ruler on the host.

python3 -I comb.py plant ROWS OUT      writes a planted head (half its share at P, a quarter at 2P, a quarter at one)
python3 -I comb.py ROWS HEARD_TSV   (ROWS read-reach's table; HEARD_TSV read-reach's heard.tsv at one tick and head)
For each place past the prompt (1,000), P the past's own period (best autocorrelation at lag 40-320 over the 640 places before it):
the share at distance 1-4 (the near string), within 3 of P, 2P, 3P (the comb's strings), and what the same width would hold if the
share between 5 and 3P+3 off the comb were spread evenly (the comb's floor).
"""
import sys
import numpy as np

OCT = [0xC0, 0xC1] + list(range(0xF5, 0x100))
LEVEL = {o: i for i, o in enumerate(OCT)}
rows = []
for line in open(sys.argv[1]) if sys.argv[1] != "plant" else []:
    label, known, nxt = line.rstrip("\n").split("\t")
    b = bytes.fromhex(known[4:]) + bytes.fromhex(nxt[4:])
    rows.append((label, np.array([LEVEL.get(o, 6) for o in b], np.float64)))

def period(x, t):
    w = x[t - 640:t] - x[t - 640:t].mean()
    d = float((w * w).sum())
    if d == 0:
        return 0, 0.0
    r = [float((w[l:] * w[:-l]).sum()) / d * len(w) / (len(w) - l) for l in range(40, 321)]
    top = max(r)
    # the first peak within a tenth of the highest, so a period's multiple never stands for it (the audio ruler's rule)
    for k in range(1, len(r) - 1):
        if r[k] >= 0.9 * top and r[k] >= r[k - 1] and r[k] >= r[k + 1]:
            return 40 + k, r[k]
    k = int(np.argmax(r))
    return 40 + k, r[k]

if sys.argv[1] == "plant":
    rows_ = rows
    rows = []
    for line in open(sys.argv[2]):
        label, known, nxt = line.rstrip("\n").split("\t")
        b = bytes.fromhex(known[4:]) + bytes.fromhex(nxt[4:])
        rows.append((label, np.array([LEVEL.get(o, 6) for o in b], np.float64)))
    out = []
    for r, (label, x) in enumerate(rows):
        for t in range(1000, len(x)):
            P, _ = period(x, t)
            if P:
                out.append(f"{r}\t{t}\t0\t-\t{t - P}:0:{2**62} {t - 2 * P}:0:{2**61} {t - 1}:0:{2**61}\t\n")
    open(sys.argv[3], "w").write("".join(out))
    sys.exit(0)
acc = {}
for line in open(sys.argv[2]):
    f = line.split("\t")
    r, t = int(f[0]), int(f[1])
    if t < 1000:
        continue
    label, x = rows[r]
    P, strength = period(x, t)
    if P == 0 or strength < 0.5:
        continue
    src = [s.split(":") for s in f[4].split(" ") if s]
    if not src:
        continue
    d = np.array([t - int(j) for j, _, _ in src], np.int64)
    p = np.array([int(s) for _, _, s in src], np.float64)
    p /= p.sum()
    near = p[(d >= 1) & (d <= 4)].sum()
    comb = [p[np.abs(d - k * P) <= 3].sum() for k in (1, 2, 3)]
    off = (d >= 5) & (d <= 3 * P + 3) & ~np.any([np.abs(d - k * P) <= 3 for k in (1, 2, 3)], axis=0)
    span = (3 * P + 3 - 4) - 3 * 7
    floor = p[off].sum() / max(span, 1) * 7
    far = p[d > 3 * P + 3].sum()
    a = acc.setdefault(label, [])
    a.append((near, *comb, floor, far, P, strength))
for label, a in acc.items():
    m = np.array(a).mean(0)
    print(f"{label}: places={len(a)} period_median={int(np.median([v[6] for v in a]))} strength={m[7]:.2f} near(1-4)={m[0]:.3f} "
          f"at_P={m[1]:.3f} at_2P={m[2]:.3f} at_3P={m[3]:.3f} floor_a_window={m[4]:.4f} beyond_3P={m[5]:.3f}")
