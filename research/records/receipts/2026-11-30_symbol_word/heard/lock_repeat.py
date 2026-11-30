#!/usr/bin/env python3
"""lock_repeat.py ROWS HEARD_TSV [KIND]: at a copy's answer items 2 and later (KIND, default copy-brackets), the head's last-tick
share on the line's OTHER items, parted by what those items share with the right one (a host ruler on a saved read).

For the right source item n: an other item k `follows the same symbol` when item k-1 holds the symbol of item n-1 (what a match on
the item written just before cannot tell from the right one), and `holds the same symbol` when item k holds item n's own. Printed:
the share on the source, then on other items that follow the same symbol (whether or not they hold it), that hold the same symbol
and do not follow it, and that do neither; with the count of such items a place, so a share is read against how many stand there."""
import sys
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
want = sys.argv[3] if len(sys.argv) > 3 else 'copy-brackets'
info = {}
for r, (label, known, nxt) in enumerate(rows):
    w = label.split(':')
    if w[0] != want: continue
    head = known.partition(' = ')[0]; toks = head.split(' ')[1:]; first = len(head.split(' ')[0]) + 1
    info[r] = (int(w[2]), first, toks)
tot = [0, 0.0, 0.0, 0.0, 0.0, 0, 0, 0]
for line in open(sys.argv[2]):
    f = line.rstrip('\n').split('\t'); r, place = int(f[0]), int(f[1])
    if r not in info: continue
    ans0, first, toks = info[r]; n = (place - ans0) // 2
    if place < ans0 or (place - ans0) % 2 or n >= len(toks) or n < 1: continue
    sh = {}
    for s in f[4].split(' '):
        if s: site, cls, share = s.split(':'); sh[int(site)] = int(share) / 2.0**63
    tot[0] += 1; tot[1] += sh.get(first + 2 * n, 0.0)
    for k in range(len(toks)):
        if k == n: continue
        p = sh.get(first + 2 * k, 0.0)
        follows = k >= 1 and toks[k - 1] == toks[n - 1]; same = toks[k] == toks[n]
        j = 0 if follows else 1 if same else 2
        tot[2 + j] += p; tot[5 + j] += 1
k = tot[0]
print(f"# {want}, items 2 and later, places={k} | its source | other items that follow the same symbol / hold the same symbol only / neither | such items a place")
print(f"  {tot[1] / k:.3f} | {tot[2] / k:.3f} / {tot[3] / k:.3f} / {tot[4] / k:.3f} | {tot[5] / k:.2f} / {tot[6] / k:.2f} / {tot[7] / k:.2f}")
