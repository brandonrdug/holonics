#!/usr/bin/env python3
"""Does a slow mode of the stream carry what the last octets miss? (a ruler; the lead, December 5)

Streams cut from her diet as the card's live run cuts them (passages up to 4096 octets drawn by the diet's shares, a stream running
on from one passage into the next). At every place, each ring's residues (5, 7, 9) of the octets behind are charged into a count that
fades by 1/F a place; the slow mode is the residue of most charge on each ring, a word on the level's own rings. The conditional code
of the next octet given the last k octets, with and without the slow mode, is read on held-out streams in nats a place, by slice:
counts from the training streams, each context's estimate drawn toward its parent's (the context one octet shorter; the slow mode's
toward the same context without it) with a weight of `beta` places.

usage: slow_mode.py STORE_DIR [places=8000000] [fade=512] [seed=1]"""
import sys
import numpy as np

DIET = [("code", 30), ("web", 15), ("science", 15), ("books", 10), ("wikidata", 7), ("theory", 7), ("logic", 7), ("acts", 5),
        ("raster", 2), ("wave", 2)]
RINGS = (5, 7, 9)
PASSAGE = 4096
STREAMS = 64

store = sys.argv[1]
opt = dict(a.split("=") for a in sys.argv[2:])
places = int(opt.get("places", 8_000_000))
fade = int(opt.get("fade", 512))
rng = np.random.default_rng(int(opt.get("seed", 1)))

slices = []
for name, share in DIET:
    lens = []
    with open(f"{store}/DOCS_{name}.tsv") as f:
        next(f)
        for line in f:
            p = line.split("\t")
            lens.append(int(p[1]) + int(p[2]))
    offs = np.concatenate([[0], np.cumsum(lens)[:-1]])
    slices.append((name, share, np.memmap(f"{store}/DOCS_{name}.bin", dtype=np.uint8, mode="r"), offs, np.array(lens)))
shares = np.array([s[1] for s in slices], dtype=float)
shares /= shares.sum()


def stream(n):
    """One stream of n octets: passages drawn in turn, with each place's slice."""
    out, kind = [], []
    got = 0
    while got < n:
        si = rng.choice(len(slices), p=shares)
        _, _, mm, offs, lens = slices[si]
        d = rng.integers(len(lens))
        take = min(int(lens[d]), PASSAGE)
        at = int(offs[d]) + (int(rng.integers(lens[d] - take + 1)) if lens[d] > take else 0)
        out.append(np.asarray(mm[at:at + take]))
        kind.append(np.full(take, si, dtype=np.uint8))
        got += take
    return np.concatenate(out)[:n], np.concatenate(kind)[:n]


def slow_mode(u):
    """Each ring's residue of most charge in the fading count of the octets before each place (not the place itself)."""
    a = 1.0 - 1.0 / fade
    n = len(u)
    word = np.zeros(n, dtype=np.int64)
    scale = 1
    for p in RINGS:
        r = (u % p).astype(np.int64)
        charge = np.zeros((n, p), dtype=np.float32)
        c = np.zeros(p, dtype=np.float64)
        L = 1024
        k = np.arange(L)
        inv = a ** (-k.astype(np.float64))
        for t0 in range(0, n, L):
            t1 = min(n, t0 + L)
            m = t1 - t0
            x = np.zeros((m, p))
            x[np.arange(m), r[t0:t1]] = 1.0
            cs = np.cumsum(x * inv[:m, None], axis=0)
            pk = a ** k[:m].astype(np.float64)
            block = pk[:, None] * (a * c[None, :] + cs)  # count including place t
            # the count before place t: shift by one
            charge[t0:t1] = np.vstack([c[None, :], block[:-1]])
            c = block[-1]
        word += scale * charge.argmax(axis=1)
        scale *= p
    return word


def lookup(train_key, test_key):
    """The training count of each test key (0 where unseen)."""
    u, c = np.unique(train_key, return_counts=True)
    i = np.clip(np.searchsorted(u, test_key), 0, len(u) - 1)
    return np.where(u[i] == test_key, c[i], 0)


def chain(train, test, back, slow, beta):
    """Each test place's probability of its octet: the unigram with half a count a value, then each longer context drawn toward
    the shorter one with weight beta, then the slow mode toward the full context."""
    tr_u = np.concatenate([u for u, _, _ in train]).astype(np.int64)
    p = None
    out = []
    for u, kind, w in test:
        u = u.astype(np.int64)
        c = lookup(tr_u, u)
        pr = (c + 0.5) / (len(tr_u) + 128.0)
        levels = [(b, False) for b in range(1, back + 1)] + ([(back, True)] if slow else [])
        for b, sl in levels:
            trk = np.concatenate([ctx(tu.astype(np.int64), tw, b, sl) for tu, _, tw in train])
            trn = np.concatenate([tu.astype(np.int64) for tu, _, _ in train])
            tk = ctx(u, w, b, sl)
            n = lookup(trk * 256 + trn, tk * 256 + u)
            t = lookup(trk, tk)
            pr = (n + beta * pr) / (t + beta)
        out.append((-np.log(pr[back:]), kind[back:]))
    return out


def ctx(u, w, back, slow):
    k = np.zeros(len(u), dtype=np.int64)
    for b in range(1, back + 1):
        k = k * 256 + np.concatenate([np.zeros(b, dtype=np.int64), u[:-b]])
    if slow:
        k = k * 315 + w
    return k


per = places // STREAMS
train, test = [], []
for s in range(STREAMS):
    u, k = stream(per)
    w = slow_mode(u)
    (train if s % 8 else test).append((u, k, w))


beta = float(opt.get("beta", 4))
print(f"places {places} in {STREAMS} streams (an eighth held out), slow mode fading by 1/{fade} a place, beta {beta}; nats a place")
names = [s[0] for s in slices]
print("  back slow  " + " ".join(f"{n:>8}" for n in names) + "      all")
for back in (1, 2, 3, 4):
    for slow in (False, True):
        res = chain(train, test, back, slow, beta)
        bits = np.concatenate([r[0] for r in res])
        kinds = np.concatenate([r[1] for r in res])
        row = [f"{bits[kinds == i].mean():8.4f}" if (kinds == i).any() else "       -" for i in range(len(names))]
        print(f"  {back:4d} {'yes' if slow else ' no':>4}  " + " ".join(row) + f" {bits.mean():8.4f}", flush=True)
