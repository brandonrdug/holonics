#!/usr/bin/env -S python3 -I
"""Her sound writes read for the two kinds of a blended write: the centroid (a level beside the source's, the shape smeared) and the
alias (a level taken from no one source, a jump speech does not make). A ruler on the host; nothing here enters the machine.

python3 -I wave_kind.py [--first N] FORMS_WRITTEN [...]    rows: label, prompt hex, written hex, reference hex; --first reads each
                                                           write and its reference over their first N samples alone
python3 -I wave_kind.py plant FORMS_WRITTEN                 the planted alias: each held reference with a fifth of its samples
                                                           replaced by a level drawn from no source (rule 11: the ruler sees
                                                           what it reports before it reports it)
"""
import sys
import numpy as np

OCT = [0xC0, 0xC1] + list(range(0xF5, 0x100))
LEVEL = {o: i for i, o in enumerate(OCT)}

def levels(h):
    b = bytes.fromhex(h[4:]) if h.startswith("hex:") else h.encode()
    out = []
    for o in b:
        if o not in LEVEL:
            break
        out.append(LEVEL[o])
    return np.array(out, np.int64)

def rows(path):
    for line in open(path):
        f = line.rstrip("\n").split("\t")
        yield f[0], levels(f[1]), levels(f[2]), levels(f[3])

def best_lag(x, lo=40, hi=320):
    x = x - x.mean()
    d = float((x * x).sum())
    if d == 0 or len(x) < 2 * hi:
        return 0, 0.0
    r = [float((x[l:] * x[:-l]).sum()) / d * len(x) / (len(x) - l) for l in range(lo, hi + 1)]
    k = int(np.argmax(r))
    return lo + k, r[k]

def read(name, x, bigram):
    n = len(x)
    if n < 3200:
        print(f"{name}: {n} samples of sound, too few to read")
        return
    step = np.abs(np.diff(x))
    share = [float((step == 0).mean()), float((step == 1).mean()), float((step == 2).mean()), float((step >= 3).mean())]
    nats = float(-np.log(bigram[x[:-1], x[1:]]).mean())
    chunks = [x[i:i + 1600] for i in range(0, n - 1599, 1600)]
    lags = [best_lag(c) for c in chunks]
    per = float(np.median([r for _, r in lags]))
    # beside its sources: the written level against the near source (one back) and the far one (one of the chunk's periods back)
    outside, between, total = 0, 0, 0
    for (lag, _), i in zip(lags, range(0, n - 1599, 1600)):
        if lag == 0:
            continue
        t = np.arange(max(i, lag), i + 1600)
        a, b, v = x[t - 1], x[t - lag], x[t]
        lo_, hi_ = np.minimum(a, b), np.maximum(a, b)
        outside += int(((v < lo_ - 1) | (v > hi_ + 1)).sum())
        between += int(((v >= lo_) & (v <= hi_)).sum())
        total += len(t)
    print(f"{name}: samples={n} mean_level={x.mean():.2f} steps(0,1,2,3+)={share[0]:.2f},{share[1]:.2f},{share[2]:.2f},{share[3]:.3f} "
          f"transition_nats={nats:.3f} period_strength_median={per:.2f} lag_median={int(np.median([l for l, _ in lags]))} "
          f"between_sources={between / max(total, 1):.3f} beyond_both_by_2+={outside / max(total, 1):.4f}")

plant = sys.argv[1:2] == ["plant"]
args = sys.argv[2:] if plant else sys.argv[1:]
first = None
if args[:1] == ["--first"]:
    first, args = int(args[1]), args[2:]
refs = []
data = {p: list(rows(p)) for p in args}
for p in data:
    for _, _, _, r in data[p]:
        refs.append(r)
    break
counts = np.ones((13, 13))
for r in refs:
    np.add.at(counts, (r[:-1], r[1:]), 1)
bigram = counts / counts.sum(1, keepdims=True)
if plant:
    draw = np.random.default_rng(0)
    for label, _, _, ref in next(iter(data.values())):
        x = ref[:8000].copy()
        hit = draw.random(len(x)) < 0.2
        x[hit] = draw.integers(0, 13, int(hit.sum()))
        read(f"{label} planted alias", x, bigram)
        read(f"{label} held", ref[:8000], bigram)
    sys.exit(0)
for p, rs in data.items():
    print("#", p.split("/")[-2])
    for label, prompt, wrote, ref in rs:
        wrote = wrote[:first] if first else wrote
        read(f"{label} hers", wrote, bigram)
        read(f"{label} held", ref[:max(len(wrote), first or 3200)], bigram)
