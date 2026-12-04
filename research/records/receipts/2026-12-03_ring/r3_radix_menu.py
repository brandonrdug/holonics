#!/usr/bin/env python3
"""Per record, the stride each ring reads a figure with, located from the record's own closed lines (a ruler, integers).

For each ring q and each candidate stride b in Z/q, a line `x op y = z` closes when val_b(z) = val_b(x) op val_b(y) mod q, with
val_b(d_k..d_0) = sum d_i b^i mod q (each digit's residue is its value mod q). The record's stride on ring q is the b every closed line
of its prompt closes under. Read: how often that b is the record's radix mod q, on rings coprime to the radix and on the others.
"""
import re, sys, collections
RINGS = [7, 9, 11, 13]
pat = re.compile(r'^(\d+) ([*+]) (\d+) = (\d+)$')
def val(s, b, q):
    v = 0
    for ch in s:
        v = (v * b + int(ch)) % q
    return v
def true_radix(lines):
    for b in range(2, 17):
        ok = True; n = 0
        for x, op, y, z in lines:
            def iv(s):
                v = 0
                for ch in s:
                    if int(ch) >= b: return None
                    v = v * b + int(ch)
                return v
            vx, vy, vz = iv(x), iv(y), iv(z)
            if None in (vx, vy, vz) or (vx * vy if op == '*' else vx + vy) != vz: ok = False; break
            n += 1
        if ok and n: return b
    return None
stats = collections.Counter(); need = collections.Counter()
for line in open(sys.argv[1], encoding='latin1'):
    w = line.rstrip('\n').split('\t')
    lines = [pat.match(l).groups() for l in w[1].split('\\n') if pat.match(l)]
    R = true_radix(lines)
    if R is None: continue
    for q in RINGS:
        cop = 'coprime' if __import__('math').gcd(q, R) == 1 else 'shares'
        alive = set(range(q))
        k = 0
        for x, op, y, z in lines:
            alive = {b for b in alive if val(z, b, q) == ((val(x, b, q) * val(y, b, q)) if op == '*' else (val(x, b, q) + val(y, b, q))) % q}
            k += 1
            if len(alive) <= 1: break
        tag = 'unique' if len(alive) == 1 else ('none' if not alive else 'plural')
        hit = (R % q) in alive
        stats[(cop, tag, hit)] += 1
        if tag == 'unique': need[k] += 1
for k, v in sorted(stats.items()): print(k, v)
print('lines needed to single out the stride:', sorted(need.items()))
