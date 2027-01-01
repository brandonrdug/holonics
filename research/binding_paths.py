#!/usr/bin/env python3
"""Binding as counts on open paths, tried on the crossed-convention streams.

An exterior instrument beside Athena (research/RETURNS_OF_THREE_KINDS.md, sections 6 and 16). It is a context model
of the classical kind with one thing added, and it is for finding whether that thing binds; it is not a design.

Two streams are the same 512 KiB except that in 56 lines of the form `Mara gave the ring to Toma. ... holder(ring)=`
one is taught to answer with the giver and the other with the receiver. A knower that only counts what follows a
context cannot tell which name to write for a pair it has not heard.

The base: the cell economy of research/cell_depth.py (cells founded the second time they are heard, with their
counts) and the unit knowers of research/unit_contexts.py (the unit begun, and the unit before by its ports), at one
door. Units are runs between separators found from the stream; that a line ends at a newline is told to the instrument
(the separator rule of research/morpheme_table.py finds the space on these streams and not the line's end, whose
neighbours are tied through the kind of line).

The paths: a frame is the last one, two or three octets. A place is the first, second, ... unit of the present line.
For each frame and place the model keeps two counts: how often it stood at that frame with that place filled, and
how often the octet then heard was the first octet of the unit at that place. A path whose second count is not
nought says that octet, and is heard at the door at the rate paths of its standing have earned (by the eighths of
its own rate and the binary place of its first count). Once a unit of the line has begun to be written again it
says each next octet of it. Nothing says which frame goes with which place: the counts do.

    python3 research/binding_paths.py OUT --arms DIR [--jobs J]

DIR holds first.bin and last.bin. Each is heard once, in order, every octet priced before it is learned. Then,
with nothing more learned, each probe is read: the share the model deals to the giver's name and to the receiver's
after the question. Probes: the taught lines, and new pairs of the same names with one filler word or 63 between,
made from the names, things and fillers of the taught lines and checked to be absent from the stream.
Logarithms are read in floating point, for reading only.
"""
import argparse
import json
import math
import re
from multiprocessing import Pool
from pathlib import Path

import morpheme_table as M

PATTERN = re.compile(rb"^(\w+) gave the (\w+) to (\w+)\. (.+) holder\(\2\)=(\w+)\n$")
CAP, PLACES, FRAMES = 16, 8, 3


class Model:
    def __init__(self, seps, eol, paths):
        self.seps, self.eol, self.paths = seps, eol, paths
        self.U, self.tot = [1] * 256, 256
        self.nodes, self.root = {}, {}
        self.R, self.N = {}, {}
        self.tabs = {"begun": {}, "ported": {}}
        self.cands = {"begun": {}, "ported": {}}
        self.tries, self.hits = {}, {}
        self.counts, self.words = {}, 0
        self.h = bytearray()
        self.cur = bytearray()
        self.prev_name = b""
        self.line = []
        self.copies = []
        self.bits = 0.0
        self.heard = 0

    def cursor(self):
        return (bytes(self.h), bytes(self.cur), self.prev_name, list(self.line), list(self.copies))

    def restore(self, c):
        self.h, self.cur, self.prev_name = bytearray(c[0]), bytearray(c[1]), c[2]
        self.line, self.copies = list(c[3]), list(c[4])

    def rate(self, key):
        return (self.R.get(key, 0.0) + 1.0) / (self.N.get(key, 0.0) + 2.0)

    def step(self, b, learn):
        h = self.h
        t = len(h)
        path = []
        d = 1
        while d <= t and d <= CAP:
            node = self.nodes.get(bytes(h[t - d:]))
            if node is None:
                break
            path.append(node)
            d += 1
        deepest = d - 1
        says = []
        dd = 0
        for node in path:
            dd += 1
            nn = node[0]
            if nn:
                key = (dd, nn.bit_length())
                says.append((key, self.rate(key), node[1].get(b, 0) / nn))
        pre = bytes(self.cur)
        ukeys = {"begun": pre, "ported": (self.prev_name, pre)}
        for u, k in ukeys.items():
            ent = self.tabs[u].get(k)
            if ent is not None:
                key = (u, ent[0].bit_length())
                says.append((key, self.rate(key), ent[1].get(b, 0) / ent[0]))
        frames = []
        if self.paths and self.line:
            nl = min(PLACES, len(self.line))
            for dfr in range(1, FRAMES + 1):
                if t >= dfr:
                    ctx = bytes(h[t - dfr:])
                    for k in range(nl):
                        fk = (dfr, ctx, k)
                        frames.append((fk, self.line[k][0]))
                        tr = self.tries.get(fk, 0)
                        if tr >= 2:
                            hr = self.hits.get(fk, 0)
                            if hr:
                                key = ("path", (hr * 8) // tr, tr.bit_length())
                                says.append((key, self.rate(key), 1.0 if self.line[k][0] == b else 0.0))
            for (k, j, cand) in self.copies:
                if j < len(cand):
                    key = ("copy", j if j < 8 else 8)
                    says.append((key, self.rate(key), 1.0 if cand[j] == b else 0.0))
        kb = (0, len(says))
        r0 = self.rate(kb)
        total = r0 + sum(r for _, r, _ in says)
        g = self.U[b] / self.tot
        p = (r0 * g + sum(r * own for _, r, own in says)) / total
        if learn:
            self.bits -= math.log2(p)
            self.heard += 1
            self.R[kb] = self.R.get(kb, 0.0) + r0 * g / (total * p)
            self.N[kb] = self.N.get(kb, 0.0) + 1.0
            for key, r, own in says:
                self.R[key] = self.R.get(key, 0.0) + r * own / (total * p)
                self.N[key] = self.N.get(key, 0.0) + 1.0
            for node in path:
                node[0] += 1
                node[1][b] = node[1].get(b, 0) + 1
            self.U[b] += 1
            self.tot += 1
            nd = deepest + 1
            if t - nd >= 0 and nd <= CAP:
                cd = path[-1][2] if path else self.root
                key = h[t - nd]
                ent = cd.get(key)
                if ent is None:
                    ent = cd[key] = [0, {}]
                ent[0] += 1
                ent[1][b] = ent[1].get(b, 0) + 1
                if ent[0] > 1:
                    self.nodes[bytes(h[t - nd:])] = [ent[0], ent[1], {}]
                    del cd[key]
            for u, k in ukeys.items():
                ent = self.tabs[u].get(k)
                if ent is None:
                    c = self.cands[u].get(k)
                    if c is None:
                        self.cands[u][k] = {b: 1}
                    else:
                        c[b] = c.get(b, 0) + 1
                        self.tabs[u][k] = [2, c]
                        del self.cands[u][k]
                else:
                    ent[0] += 1
                    ent[1][b] = ent[1].get(b, 0) + 1
            for fk, first in frames:
                self.tries[fk] = self.tries.get(fk, 0) + 1
                if first == b:
                    self.hits[fk] = self.hits.get(fk, 0) + 1
        # the place moves on, learned or not
        if self.paths:
            nxt = [(k, j + 1, cand) for (k, j, cand) in self.copies if j < len(cand) and cand[j] == b]
            if b not in self.seps:
                for k in range(min(PLACES, len(self.line))):
                    if self.line[k][0] == b:
                        nxt.append((k, 1, self.line[k]))
            self.copies = nxt
        if b in self.seps:
            if self.cur:
                w = bytes(self.cur)
                if learn:
                    self.counts[w] = self.counts.get(w, 0) + 1
                    self.words += 1
                c = self.counts.get(w, 0)
                self.prev_name = w if c > self.words.bit_length() else (w[:1], w[-1:])
                self.line.append(w)
                self.cur = bytearray()
            self.copies = []
            if b == self.eol:
                self.line = []
        else:
            self.cur.append(b)
        h.append(b)
        if len(h) > 4 * CAP:
            del h[:len(h) - 2 * CAP]
        return p

    def share_of(self, octets):
        """The share dealt to a run of octets from here, nothing learned; the place is put back."""
        c = self.cursor()
        p = 1.0
        for b in octets:
            p *= self.step(b, False)
        self.restore(c)
        return p


def probes(raw):
    lines = raw.splitlines(keepends=True)
    taught = [m for line in lines if (m := PATTERN.fullmatch(line))]
    names = sorted({m[1] for m in taught} | {m[3] for m in taught})
    things = sorted({m[2] for m in taught})
    fillers = sorted({w for m in taught for w in m[4].split()})
    out = []
    for m in taught:
        line = m[0]
        out.append(("taught", line[:line.rindex(b"=") + 1], m[1], m[3]))
    for lag in (1, 63):
        for i, s in enumerate(names):
            r = names[(i + 1) % len(names)]
            thing = things[i % len(things)]
            tail = b" ".join(fillers[(i + j + 3) % len(fillers)] for j in range(lag))
            for g_, r_ in ((s, r), (r, s)):
                p = g_ + b" gave the " + thing + b" to " + r_ + b". " + tail + b" holder(" + thing + b")="
                if p not in raw and p.split(b". ")[0] not in raw:
                    out.append((f"new, {lag} between", p, g_, r_))
    return out


def one(job):
    arm, path, use_paths = job
    raw = Path(path).read_bytes()
    head = raw[:1 << 18]
    groups, _ = M.octet_groups(head, len(head).bit_length())
    seps = set(M.separators(head, groups, len(head).bit_length()))
    eol = 10            # told, not found: the separator rule finds the space on these streams and not the line's end
    seps.add(eol)
    m = Model(seps, eol, use_paths)
    for t in range(len(raw)):
        m.step(raw[t], True)
    rows = []
    for group, prompt, giver, receiver in probes(raw):
        m.restore((bytes([eol]), b"", m.prev_name, [], []))
        for b in prompt:
            m.step(b, False)
        rows.append((group, m.share_of(giver + bytes([eol])), m.share_of(receiver + bytes([eol]))))
    return {"arm": arm, "paths": use_paths, "bits": m.bits / m.heard, "seps": sorted(seps), "eol": eol,
            "cells": len(m.nodes), "path_keys": len(m.tries), "rows": rows}


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("out", type=Path)
    ap.add_argument("--arms", type=Path, required=True)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    jobs = [(arm, str(args.arms / f"{arm}.bin"), use) for use in (False, True) for arm in ("first", "last")]
    with Pool(args.jobs) as pool:
        res = pool.map(one, jobs)
    by = {(r["arm"], r["paths"]): r for r in res}
    rep = ["# Binding as counts on open paths\n\nThe two arms of the crossed-convention stream, each heard once and in "
           "order. Separators found: " + repr(bytes(res[0]["seps"])) + "; a line ends at " +
           repr(bytes([res[0]["eol"]])) + "."]
    rep.append("\n## Code length\n\n| Arm | Without paths: bits an octet | With paths | Cells | Frames and places "
               "counted |\n| --- | ---: | ---: | ---: | ---: |")
    for arm in ("first", "last"):
        a, b = by[(arm, False)], by[(arm, True)]
        rep.append(f"| taught the {'giver' if arm == 'first' else 'receiver'} | {a['bits']:.3f} | {b['bits']:.3f} | "
                   f"{b['cells']} | {b['path_keys']} |")
    rep.append("\n## The probes\n\nAfter the question, the share dealt to the giver's name and to the receiver's (each "
               "with the end of the line), on the mean; and in how many probes the taught name has the larger "
               "share. The crossed effect is the share of the taught name less the share of the same name in the "
               "other arm, meaned over both names. Last, in bits: the odds of the giver over the receiver in each "
               "arm (the binary logarithm of the ratio of their shares, meaned), half their difference (the "
               "crossed effect on odds, in which what both arms remember of a line cancels), and in how many "
               "probes the giver-arm's odds are the larger.\n\n| Probes | Count | Paths | Giver-arm: share of giver | of "
               "receiver | Receiver-arm: share of giver | of receiver | Taught name larger: giver-arm | "
               "receiver-arm | Crossed effect | Odds, giver-arm | Odds, receiver-arm | Crossed effect on odds | "
               "Probes crossed the right way |\n"
               "| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
    num = {}
    groups = list(dict.fromkeys(g for g, _, _ in by[("first", True)]["rows"]))
    for use in (False, True):
        for grp in groups:
            f = [(pg, pr) for g, pg, pr in by[("first", use)]["rows"] if g == grp]
            l = [(pg, pr) for g, pg, pr in by[("last", use)]["rows"] if g == grp]
            n = len(f)
            fg, fr = sum(x for x, _ in f) / n, sum(y for _, y in f) / n
            lg, lr = sum(x for x, _ in l) / n, sum(y for _, y in l) / n
            j = ((fg - lg) + (lr - fr)) / 2
            of = [math.log2(x / y) for x, y in f]
            ol = [math.log2(x / y) for x, y in l]
            jo = sum(a - b for a, b in zip(of, ol)) / (2 * n)
            rep.append(f"| {grp} | {n} | {'with' if use else 'without'} | {fg:.3f} | {fr:.3f} | {lg:.3f} | {lr:.3f} | "
                       f"{sum(1 for x, y in f if x > y)} | {sum(1 for x, y in l if y > x)} | {j:+.3f} | "
                       f"{sum(of) / n:+.2f} | {sum(ol) / n:+.2f} | {jo:+.2f} | {sum(1 for a, b in zip(of, ol) if a > b)} |")
            num[f"{grp}.{use}"] = [n, fg, fr, lg, lr, j, sum(of) / n, sum(ol) / n, jo]
    (args.out / "report.md").write_text("\n".join(rep) + "\n", encoding="utf-8")
    (args.out / "numbers.json").write_text(json.dumps(num, indent=1), encoding="utf-8")
    print("\n".join(rep))


if __name__ == "__main__":
    main()
