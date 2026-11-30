"""A ceiling, never a law: the still head's shares read by whole identity (each source's class), as they stand and kept to the comb
(sources within 3 of P, 2P, 3P, the past's own period, a cut chosen by hand), against the held speech's next sample.
python3 -I ceiling.py ROWS HEARD_TSV"""
import sys
import numpy as np
exec(open(sys.argv[0].replace("ceiling.py", "comb.py")).read().split("acc = {}")[0].replace('if sys.argv[1] == "plant":', 'if False:'))
OCTS = [0xC0, 0xC1] + list(range(0xF5, 0x100))
raw = []
for line in open(sys.argv[1]):
    label, known, nxt = line.rstrip("\n").split("\t")
    raw.append(bytes.fromhex(known[4:]) + bytes.fromhex(nxt[4:]))
level_of_class = {}
res = {}
for line in open(sys.argv[2]):
    f = line.split("\t")
    r, t, cls = int(f[0]), int(f[1]), int(f[2])
    src = [s.split(":") for s in f[4].split(" ") if s]
    for j, c, _ in src:
        o = raw[r][int(j)]
        if o in OCTS:
            level_of_class[int(c)] = OCTS.index(o)
    if t < 1000:
        continue
    label, x = rows[r]
    P, strength = period(x, t)
    if P == 0 or strength < 0.5 or raw[r][t] not in OCTS:
        continue
    true = OCTS.index(raw[r][t])
    d = np.array([t - int(j) for j, _, _ in src]); p = np.array([float(s) for _, _, s in src]); lv = np.array([OCTS.index(raw[r][int(j)]) if raw[r][int(j)] in OCTS else -1 for j, _, _ in src])
    comb = np.any([np.abs(d - k * P) <= 3 for k in (1, 2, 3)], axis=0)
    out = []
    for keep in (np.ones(len(d), bool), comb):
        q = np.zeros(13)
        np.add.at(q, lv[keep & (lv >= 0)], p[keep & (lv >= 0)])
        if q.sum() == 0:
            out.append(None); continue
        q /= q.sum()
        out.append((q[true], abs(int(np.argmax(q)) - true) <= 1, abs(float((q * np.arange(13)).sum()) - true)))
    res.setdefault(label, []).append(out)
for label, rs in res.items():
    full = [o[0] for o in rs if o[0] and o[1]]; comb = [o[1] for o in rs if o[0] and o[1]]
    if not full:
        continue
    f, c = np.array(full), np.array(comb)
    print(f"{label}: places={len(f)} share_on_the_next_level full={f[:,0].mean():.3f} comb={c[:,0].mean():.3f} | top_within_one_level (a ruler) "
          f"full={f[:,1].mean():.3f} comb={c[:,1].mean():.3f} | mean_level_off_by full={f[:,2].mean():.2f} comb={c[:,2].mean():.2f}")
