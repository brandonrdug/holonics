#!/usr/bin/env python3
"""Which rings her stream answers (a ruler; the level-0 lead, December 5, for the medium's reads 1 and 2).

A ring of n sites carried one site a tick and driven by the arriving octet presents, at each tick, what arrived n ticks before; the
share of ticks at which the arriving octet is the one the ring presents is the ring's match with the stream, its gain on the
stream's modes that n shares (RingFold.shared_modes). Read slice by slice over passages cut as the live run cuts them, for every
ring of 1 to 128 sites, beside the share the octets' own frequencies give with no period at all (sum of squared shares). A slice's
rings that stand well above that floor are the periods its passages close on.

usage: ring_answers.py STORE_DIR [octets=2000000] [seed=1]"""
import sys, numpy as np
store = sys.argv[1]
opt = dict(a.split('=') for a in sys.argv[2:])
total = int(opt.get('octets', 2_000_000)); rng = np.random.default_rng(int(opt.get('seed', 1)))
SLICES = ['books', 'code', 'logic', 'science', 'theory', 'web', 'wikidata', 'acts', 'world', 'raster', 'wave']
print(f"octets a slice {total}, passages of up to 4096; rings 1 to 128; floor = sum of squared octet shares")
for name in SLICES:
    try:
        lens = []
        with open(f'{store}/DOCS_{name}.tsv') as f:
            next(f)
            for line in f:
                p = line.split('\t'); lens.append(int(p[1]) + int(p[2]))
    except FileNotFoundError:
        continue
    lens = np.array(lens); offs = np.concatenate([[0], np.cumsum(lens)[:-1]])
    mm = np.memmap(f'{store}/DOCS_{name}.bin', dtype=np.uint8, mode='r')
    match = np.zeros(129); count = np.zeros(129); hist = np.zeros(256); got = 0
    while got < total:
        d = rng.integers(len(lens)); take = int(min(lens[d], 4096))
        at = int(offs[d]) + (int(rng.integers(lens[d] - take + 1)) if lens[d] > take else 0)
        u = np.asarray(mm[at:at + take]).astype(np.int16)
        hist += np.bincount(u, minlength=256)
        for n in range(1, 129):
            if len(u) > n:
                match[n] += (u[n:] == u[:-n]).sum(); count[n] += len(u) - n
        got += take
    share = hist / hist.sum(); floor = (share ** 2).sum()
    rate = match[1:] / np.maximum(count[1:], 1)
    top = np.argsort(-rate)[:8] + 1
    print(f"{name:9s} floor {floor:.3f} | rings answering most (sites: match): " + ', '.join(f'{n}: {rate[n-1]:.3f}' for n in top))
