"""Her carry circles on held speech: each circle's turn and leak at every place, read as a period and a group. A ruler on the host.

python3 -I circle_periods.py ROWS GATES_DIR    (read-reach `gates`: gates.tsv a line a row, gates.i32 [place][2C], real then imaginary
on 2^-30). For each voice, over places from 1,000 on: each circle's mean turn (radians a sample, its circular mean over the places) and
its spread, its period 2 pi / |turn| in samples, its keep |gamma| and group N = 1 / (1 - |gamma|) in samples; then the circles whose
period stands within a tenth of the voice's own (comb.py's autocorrelation over the held past) or of its double, and whose group
reaches a period (N >= P): the circles that could carry that voice's period through a cycle.
"""
import sys
import numpy as np

OCT = [0xC0, 0xC1] + list(range(0xF5, 0x100))
LEVEL = {o: i for i, o in enumerate(OCT)}
rows = []
for line in open(sys.argv[1]):
    label, known, nxt = line.rstrip("\n").split("\t")
    b = bytes.fromhex(known[4:]) + bytes.fromhex(nxt[4:])
    rows.append((label, np.array([LEVEL.get(o, 6) for o in b], np.float64)))
lens = [int(l.split("\t")[1]) for l in open(sys.argv[2] + "/gates.tsv")]
raw = np.fromfile(sys.argv[2] + "/gates.i32", dtype="<i4").astype(np.float64)
C = raw.size // sum(lens) // 2
at = 0
def period(x, t):
    w = x[t - 640:t] - x[t - 640:t].mean()
    d = float((w * w).sum())
    if d == 0:
        return 0, 0.0
    r = [float((w[l:] * w[:-l]).sum()) / d * len(w) / (len(w) - l) for l in range(40, 321)]
    top = max(r)
    for k in range(1, len(r) - 1):
        if r[k] >= 0.9 * top and r[k] >= r[k - 1] and r[k] >= r[k + 1]:
            return 40 + k, r[k]
    return 40 + int(np.argmax(r)), top
for (label, x), n in zip(rows, lens):
    g = raw[at:at + n * 2 * C].reshape(n, 2 * C)
    at += n * 2 * C
    z = (g[:, :C] + 1j * g[:, C:]) / 2.0 ** 30
    z = z[1000:]
    keep = np.abs(z)
    turn = np.angle(z)
    mean_turn = np.angle(np.exp(1j * turn).mean(0))
    spread = 1 - np.abs(np.exp(1j * turn).mean(0))   # circular variance of the turn over places
    per = np.where(np.abs(mean_turn) > 1e-9, 2 * np.pi / np.abs(mean_turn), np.inf)
    N = 1 / np.maximum(1 - np.median(keep, 0), 1e-9)
    Ps = [period(x, t) for t in range(1000, len(x), 50)]
    Pv = int(np.median([p for p, s in Ps if p])) if Ps else 0
    sv = float(np.median([s for p, s in Ps if p])) if Ps else 0
    near = [(c, per[c], N[c]) for c in range(C) if Pv and (abs(per[c] - Pv) <= Pv / 10 or abs(per[c] - 2 * Pv) <= Pv / 5)]
    ring = [t for t in near if t[2] >= Pv]
    print(f"{label}: voice period {Pv} (strength {sv:.2f}); circles' period median {np.median(per[np.isfinite(per)]):.1f}, "
          f"quartiles {np.percentile(per[np.isfinite(per)], 25):.1f} to {np.percentile(per[np.isfinite(per)], 75):.1f}; group N median "
          f"{np.median(N):.1f}, max {N.max():.1f}; turn spread median {np.median(spread):.3f}; circles of period within a tenth of P or 2P: "
          f"{len(near)}, of which reach a period (N >= P): {len(ring)}")
    hist, edges = np.histogram(np.clip(per, 1, 1e4), bins=[1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1e4])
    print("   periods by octave (samples): " + " ".join(f"[{int(a)},{int(b)})={h}" for a, b, h in zip(edges[:-1], edges[1:], hist)))
    hist, edges = np.histogram(N, bins=[1, 2, 4, 8, 16, 32, 64, 128, 256, 1e9])
    print("   groups by octave (samples):  " + " ".join(f"[{int(a)},{int(b) if b < 1e8 else 'inf'})={h}" for a, b, h in zip(edges[:-1], edges[1:], hist)))
