#!/usr/bin/env python3
"""Where is the remaining code length: in the depth of the cell economy?

An exterior instrument beside Athena (research/RETURNS_OF_THREE_KINDS.md, sections 9 to 11). Each stream is heard
once and in order and each octet is priced before it is learned.

The economy: a cell is a context, the last d octets. The cell of one octet more (one further back) is a candidate of
its parent, counted each time it is heard; it is founded when its count passes the price, the binary places of the
octets heard, and from then on keeps the counts of what follows it. No depth is fixed: a context deepens where its
count pays. Cells are not dissolved here.

Hearing: every founded cell on the path of the present context speaks its own counts, and all speak at one door
with the law of single octets, each in proportion to the rate its credit has earned (by its depth and the binary
place of the count it speaks from).

Read:
1. Depth. The same economy with its depth capped at 1, 2, 3, 4, 6, 8, 16, and uncapped.
2. Price. The same at half, a quarter and an eighth of the price, and with a candidate founded the second time
   it is heard (depth capped at 16).
3. Founding by shared count. The stream so far is kept in at most eight equal placements (their size doubles as the
   stream grows). A candidate is founded when its count passes the price and the placements share it:
   2 x mean_{i != j} c_i c_j >= mean_i c_i (c_i - 1).
4. Turnover on top: the counts of the last 2^j octets for every j speak at the same door.
5. The twin: the same cells heard one over another, the deepest last, an unseen successor keeping the share of the
   kinds seen (the escape of PPM, method C, without exclusion).
6. xz and bzip2 on the same octets.
8. Dissolution (`--dissolve`): a cell weighed each time its age doubles, against the price at that age, and
   dissolved into its parent when the last half of its life did not pay; beside cells founded dear and kept, and
   a fixed budget as a probe.
7. What the price is paid in (`--price`): hearings, with the cell founded empty or with the counts it kept as a
   candidate; or saved code length, a candidate founded when what it would have saved passes the price in bits.

    python3 research/cell_depth.py OUT --data DATA [--octets N] [--jobs J]

Logarithms are read in floating point, for reading only.
"""
import argparse
import bz2
import json
import lzma
import math
from multiprocessing import Pool
from pathlib import Path

import periodic_table as P

LN2 = math.log(2.0)


def economy(x, cap=None, shared=False, turnover=False, chain=False, shift=0, second=False, keep=False,
            saving=False):
    """shift: the price is the binary places of the octets heard, shifted down by this many places.
    second: a candidate is founded the second time it is heard (a price of one).
    keep: a candidate keeps the counts of what follows it, and is founded with them.
    saving: the price is paid in bits and not in hearings: a candidate (keeping its counts) is founded when the
    code length it would have saved, speaking over the share actually dealt, passes the price."""
    keep = keep or saving
    n = len(x)
    U = [1] * 256
    tot = 256
    nodes = {}
    root = {}
    R, N = {}, {}
    bits = 0.0
    log2 = math.log2
    founded = 0
    deep = 0
    depth_sum = 0
    ep, S = 0, 1
    if turnover:
        places = list(range(n.bit_length(), 3, -1))
        E = [[[0] * 256 for _ in range(256)] for _ in places]
        Ea = [[0] * 256 for _ in places]
    for t in range(1, n):
        b = x[t]
        a = x[t - 1]
        price = 1 if second else t.bit_length() >> shift
        path = []
        d = 1
        while d <= t and (cap is None or d <= cap):
            node = nodes.get(x[t - d:t])
            if node is None:
                break
            path.append(node)
            d += 1
        deepest = d - 1
        depth_sum += deepest
        g = U[b] / tot
        if chain:
            p = g
            for node in path:
                nn = node[0]
                if nn:
                    kinds = len(node[1])
                    p = (node[1].get(b, 0) + kinds * p) / (nn + kinds)
        else:
            says = []
            total = 0.0
            dd = 0
            for node in path:
                dd += 1
                nn = node[0]
                if nn:
                    key = (dd, nn.bit_length())
                    r = (R.get(key, 0.0) + 1.0) / (N.get(key, 0.0) + 2.0)
                    says.append((key, r, node[1].get(b, 0) / nn))
                    total += r
            if turnover:
                for j in range(len(places)):
                    ea = Ea[j][a]
                    if ea:
                        key = (-1 - j, ea.bit_length())
                        r = (R.get(key, 0.0) + 1.0) / (N.get(key, 0.0) + 2.0)
                        says.append((key, r, E[j][a][b] / ea))
                        total += r
            kb = (0, len(says))
            r0 = (R.get(kb, 0.0) + 1.0) / (N.get(kb, 0.0) + 2.0)
            total += r0
            p = r0 * g
            for (_, r, own) in says:
                p += r * own
            p /= total
            R[kb] = R.get(kb, 0.0) + r0 * g / (total * p)
            N[kb] = N.get(kb, 0.0) + 1.0
            for (key, r, own) in says:
                R[key] = R.get(key, 0.0) + r * own / (total * p)
                N[key] = N.get(key, 0.0) + 1.0
        bits -= log2(p)
        for node in path:
            node[0] += 1
            node[1][b] = node[1].get(b, 0) + 1
        U[b] += 1
        tot += 1
        if turnover:
            for j, pl in enumerate(places):
                W = 1 << pl
                if t > W:
                    i0 = x[t - W - 1]
                    E[j][i0][x[t - W]] -= 1
                    Ea[j][i0] -= 1
                E[j][a][b] += 1
                Ea[j][a] += 1
        # the candidate: the present context one octet deeper than its deepest founded cell
        nd = deepest + 1
        if t - nd >= 0 and (cap is None or nd <= cap):
            cands = path[-1][2] if path else root
            key = x[t - nd]
            if shared:
                while t >= 8 * S:
                    S *= 2
                    ep += 1
                ent = cands.get(key)
                if ent is None:
                    ent = cands[key] = [ep, 0, 0, 0, 0, 0, 0, 0, 0]
                while ent[0] < ep:
                    ent[1:] = [ent[1] + ent[2], ent[3] + ent[4], ent[5] + ent[6], ent[7] + ent[8], 0, 0, 0, 0]
                    ent[0] += 1
                cur = t // S
                ent[1 + cur] += 1
                k = cur + 1
                s = q = 0
                for c in ent[1:1 + k]:
                    s += c
                    q += c * c
                ok = s > price and k >= 2 and 2 * (s * s - q) >= (q - s) * (k - 1)
            elif keep:
                ent = cands.get(key)
                if ent is None:
                    ent = cands[key] = [0, {}, 0.0]
                nn = ent[0]
                if saving and nn:
                    kinds = len(ent[1])
                    ent[2] += log2((ent[1].get(b, 0) + kinds * p) / ((nn + kinds) * p))
                ent[0] = nn + 1
                ent[1][b] = ent[1].get(b, 0) + 1
                ok = ent[2] > price if saving else ent[0] > price
                if ok:
                    nodes[x[t - nd:t]] = [ent[0], ent[1], {}]
                    del cands[key]
                    founded += 1
                    if nd > deep:
                        deep = nd
                    ok = False
            else:
                c = cands.get(key, 0) + 1
                cands[key] = c
                ok = c > price
            if ok:
                nodes[x[t - nd:t]] = [0, {}, {}]
                del cands[key]
                founded += 1
                if nd > deep:
                    deep = nd
    return {"bits": bits / (n - 1), "cells": founded, "deepest": deep, "mean_depth": depth_sum / (n - 1)}


def turning(x, cap=16, found_bits=None, found_shift=0, weigh=None, first=6, budget=None, policy="saving",
            clock=None, horizon=None, budget_shift=None, gaps=False, memory=None, snap=False, state=False,
            self_rate=False):
    """The economy with dissolution. A candidate keeps its counts and is founded when what it would have saved
    passes `found_bits` bits (or the price, shifted down by `found_shift` places, when that is None).

    What a founded cell saves at a hearing is the share dealt to the octet heard with the cell at the door, over
    the share that would have been dealt without it (in bits).

    weigh (a whole number m): no cap. A cell is weighed each time its age doubles (first at 2^first octets): if it
    has no founded cell beneath it and what it saved over the last half of its life is below the price at that age
    (the binary places of the age) times 2^m, it is dissolved into its parent; otherwise it begins a new half.

    clock (a whole number m): no cap. A cell keeps its own clock, its mean return time (the octets between its
    first and last hearing over its hearings less one). A silence of k of its return times is k x log2(e) bits of
    evidence that it no longer returns as it did; when that passes the price (the binary places of the octets
    heard) times 2^m, and nothing is founded beneath it, it is dissolved into its parent.

    horizon (a whole number k): no cap. One ratio for every cell: a cell with nothing founded beneath it is
    dissolved when it has not been heard for more than 2^-k of the octets heard so far.

    budget_shift (c): the probe with a budget that grows with the stream, the octets heard over 2^c.
    gaps: also return, by the length of the silence before a hearing as a share of the octets heard (more than a
    half, a quarter, ... a 128th, or less), the hearings of founded cells and what they saved at them.

    memory (bits): with `horizon`. A cell returns when it is heard after a silence of more than a quarter of
    the horizon. From its first return it also keeps the counts heard since its last return, and its memory is
    what its whole counts saved over what those fresh counts alone would have. A cell whose memory is above
    `memory` bits is not dissolved for silence: what it remembers still holds when it returns.

    self_rate: the economy sets its own ratio. Each time the octets heard double it notes every cell's silence
    (more than a half of the octets heard, a quarter to a half, ...). At the next doubling it reads, for each of
    those silences, the share of cells heard again (a cell dissolved and founded again counts). The ratio for the
    coming doubling is the shortest silence such that it and every longer one were less likely than not to be
    heard again; if cells silent for more than a half were as likely as not to return, nothing is dissolved.

    snap: at half the stream, note each cell's silence; at the end, say by that silence (as a share of the octets
    heard then) how many cells were heard again before the stream doubled, and what they saved after.
    state: also return what is needed to write from the economy as it stands at the end.

    budget: a probe only. Past that many cells, the cells with nothing beneath them that saved least since the
    last sweep (policy "saving"), or were heard longest ago (policy "stale"), are dissolved down to the budget."""
    n = len(x)
    U = [1] * 256
    tot = 256
    nodes = {}
    root = {}
    R, N = {}, {}
    due = {}
    ever = set()
    bits = 0.0
    log2 = math.log2
    founded = dissolved = refounded = 0
    live_sum = peak = 0
    gap_sav = [0.0] * 9
    gap_n = [0] * 9
    ret_shift = (horizon + 2) if horizon is not None else 3
    track = gaps or memory is not None
    mem_full = mem_fresh = 0.0
    all_sav = 0.0
    kept_law = 0
    if budget_shift is not None:
        policy = "stale"
    half = n // 2
    snapped = None
    mark = 1024
    noted = None
    regained = set()
    own_k = None
    chosen = []
    sweep_every = 0
    for t in range(1, n):
        b = x[t]
        if self_rate and t == mark:
            if noted is not None:
                cells_k = [0] * 8
                again_k = [0] * 8
                for c, (k, at) in noted.items():
                    cells_k[k] += 1
                    nd_ = nodes.get(c)
                    if (nd_ is not None and nd_[5] > at) or c in regained:
                        again_k[k] += 1
                own_k = None
                for k in range(1, 7):
                    if cells_k[k] >= 16 and 2 * again_k[k] < cells_k[k]:
                        own_k = k
                    else:
                        break
                chosen.append(own_k or 0)
            noted = {}
            for c, nd_ in nodes.items():
                sil = t - nd_[5]
                k = 1
                while k < 7 and sil <= (t >> k):
                    k += 1
                noted[c] = (k, t)
            regained = set()
            sweep_every = max(1, t >> ((own_k or 1) + 3))
            mark *= 2
        if self_rate and own_k is not None and t % sweep_every == 0:
            reach = t >> own_k
            gone = [c for c, nd_ in nodes.items() if nd_[4] == 0 and t - nd_[5] > reach]
            for c in sorted(gone, key=len, reverse=True):
                del nodes[c]
                dissolved += 1
                if len(c) > 1:
                    par = nodes.get(c[1:])
                    if par is not None:
                        par[4] -= 1
        if snap and t == half:
            snapped = {c: (nd_[5], nd_[12]) for c, nd_ in nodes.items()}
        if budget_shift is not None:
            budget = max(64, t >> budget_shift)
        path = []
        d = 1
        while d <= t and d <= cap:
            node = nodes.get(x[t - d:t])
            if node is None:
                break
            path.append(node)
            d += 1
        deepest = d - 1
        g = U[b] / tot
        says = []
        spoke = []
        total = 0.0
        dd = 0
        for node in path:
            dd += 1
            nn = node[0]
            if nn:
                key = (dd, nn.bit_length())
                r = (R.get(key, 0.0) + 1.0) / (N.get(key, 0.0) + 2.0)
                own = node[1].get(b, 0) / nn
                says.append((key, r, own))
                spoke.append((r, own))
                total += r
            else:
                spoke.append(None)
        kb = (0, len(says))
        r0 = (R.get(kb, 0.0) + 1.0) / (N.get(kb, 0.0) + 2.0)
        total += r0
        p = r0 * g
        for (_, r, own) in says:
            p += r * own
        p /= total
        R[kb] = R.get(kb, 0.0) + r0 * g / (total * p)
        N[kb] = N.get(kb, 0.0) + 1.0
        for (key, r, own) in says:
            R[key] = R.get(key, 0.0) + r * own / (total * p)
            N[key] = N.get(key, 0.0) + 1.0
        bits -= log2(p)
        for node, sp in zip(path, spoke):
            nn = node[0]
            if nn:
                # what this cell saved here: the share dealt with it at the door over the share without it
                r, own = sp
                without = (p * total - r * own) / (total - r)
                e = log2(p / without)
                node[3] += e
                node[12] += e
                if gaps:
                    gap = t - node[5]
                    k = 1
                    while k < 8 and gap <= (t >> k):
                        k += 1
                    gap_sav[k] += e
                    gap_n[k] += 1
                if track:
                    all_sav += e
                    if t - node[5] > (t >> ret_shift):
                        node[8] = {}
                        node[9] = 0
                        node[11] += 1
                    if node[11]:
                        fn = node[9]
                        ef = 0.0
                        if fn:
                            # the same, had it spoken from the counts heard since its last return
                            ef = log2((p * total - r * own + r * node[8].get(b, 0) / fn) / (total - r) /
                                      without * (total - r) / total)
                        node[10] += e - ef
                        mem_full += e
                        mem_fresh += ef
                        node[8][b] = node[8].get(b, 0) + 1
                        node[9] = fn + 1
            node[0] = nn + 1
            node[1][b] = node[1].get(b, 0) + 1
            node[5] = t
        U[b] += 1
        tot += 1
        nd = deepest + 1
        if t - nd >= 0 and nd <= cap:
            cands = path[-1][2] if path else root
            key = x[t - nd]
            ent = cands.get(key)
            if ent is None:
                ent = cands[key] = [0, {}, 0.0, t]
            nn = ent[0]
            if nn:
                kinds = len(ent[1])
                ent[2] += log2((ent[1].get(b, 0) + kinds * p) / ((nn + kinds) * p))
            ent[0] = nn + 1
            ent[1][b] = ent[1].get(b, 0) + 1
            need = found_bits if found_bits is not None else (t.bit_length() >> found_shift)
            if ent[2] > need:
                ctx = x[t - nd:t]
                nodes[ctx] = [ent[0], ent[1], {}, 0.0, 0, t, t, ent[3], None, 0, 0.0, 0, 0.0]
                del cands[key]
                if path:
                    path[-1][4] += 1
                founded += 1
                if self_rate and noted is not None and ctx in noted:
                    regained.add(ctx)
                if ctx in ever:
                    refounded += 1
                else:
                    ever.add(ctx)
                if weigh is not None:
                    due.setdefault(t + (1 << first), []).append((ctx, t, first))
                if horizon is not None:
                    due.setdefault(t + (t >> horizon) + 1, []).append((ctx, t, 0))
                if clock is not None:
                    beats = t.bit_length() * LN2 * 2.0 ** clock
                    per = (t - ent[3]) / max(1, ent[0] - 1)
                    due.setdefault(t + int(beats * max(per, 1.0)) + 1, []).append((ctx, t, 0))
        if horizon is not None:
            lst = due.pop(t, None)
            if lst:
                reach = t >> horizon
                for (ctx, born, _) in lst:
                    node = nodes.get(ctx)
                    if node is None or node[6] != born:
                        continue
                    if t - node[5] > reach:
                        if memory is not None and node[10] > memory:
                            kept_law += 1
                            due.setdefault(t + reach + 1, []).append((ctx, born, 0))
                        elif node[4] == 0:
                            del nodes[ctx]
                            dissolved += 1
                            if len(ctx) > 1:
                                par = nodes.get(ctx[1:])
                                if par is not None:
                                    par[4] -= 1
                        else:
                            due.setdefault(t + (reach >> 3) + 1, []).append((ctx, born, 0))
                    else:
                        due.setdefault(node[5] + reach + 1, []).append((ctx, born, 0))
        elif clock is not None:
            lst = due.pop(t, None)
            if lst:
                beats = t.bit_length() * LN2 * 2.0 ** clock
                for (ctx, born, _) in lst:
                    node = nodes.get(ctx)
                    if node is None or node[6] != born:
                        continue
                    per = max((node[5] - node[7]) / max(1, node[0] - 1), 1.0)
                    if t - node[5] >= beats * per:
                        if node[4] == 0:
                            del nodes[ctx]
                            dissolved += 1
                            if len(ctx) > 1:
                                par = nodes.get(ctx[1:])
                                if par is not None:
                                    par[4] -= 1
                        else:
                            due.setdefault(t + int(per) + 1, []).append((ctx, born, 0))
                    else:
                        due.setdefault(node[5] + int(beats * per) + 1, []).append((ctx, born, 0))
        elif weigh is not None:
            lst = due.pop(t, None)
            if lst:
                for (ctx, born, j) in lst:
                    node = nodes.get(ctx)
                    if node is None or node[6] != born:
                        continue
                    need = (j + 1) * 2.0 ** weigh
                    if node[4] == 0 and node[3] < need:
                        del nodes[ctx]
                        dissolved += 1
                        if len(ctx) > 1:
                            par = nodes.get(ctx[1:])
                            if par is not None:
                                par[4] -= 1
                    else:
                        node[3] = 0.0
                        due.setdefault(born + (1 << (j + 1)), []).append((ctx, born, j + 1))
        elif budget is not None and len(nodes) > budget + (budget >> 3):
            leaves = [(nd_[3] if policy == "saving" else nd_[5], c) for c, nd_ in nodes.items() if nd_[4] == 0]
            leaves.sort()
            for _, ctx in leaves[:len(nodes) - budget]:
                del nodes[ctx]
                dissolved += 1
                if len(ctx) > 1:
                    par = nodes.get(ctx[1:])
                    if par is not None:
                        par[4] -= 1
            if policy == "saving":
                for nd_ in nodes.values():
                    nd_[3] = 0.0
        live = len(nodes)
        live_sum += live
        if live > peak:
            peak = live
    out = {"bits": bits / (n - 1), "founded": founded, "dissolved": dissolved, "refounded": refounded,
           "mean_cells": live_sum / (n - 1), "peak": peak, "final": len(nodes)}
    if gaps:
        out["gap_saving"] = gap_sav[1:]
        out["gap_hearings"] = gap_n[1:]
    if track:
        out["saving"] = all_sav
        out["returned_full"] = mem_full
        out["returned_fresh"] = mem_fresh
        out["spared"] = kept_law
    if self_rate:
        out["chosen"] = chosen
    if snapped is not None:
        cells = [0] * 8
        again = [0] * 8
        after = [0.0] * 8
        for c, (last, sav) in snapped.items():
            nd_ = nodes.get(c)
            sil = half - last
            k = 1
            while k < 7 and sil <= (half >> k):
                k += 1
            cells[k] += 1
            if nd_ is not None:
                if nd_[5] > half:
                    again[k] += 1
                after[k] += nd_[12] - sav
        new = [nd_[12] for c, nd_ in nodes.items() if c not in snapped]
        out["snap"] = {"cells": cells[1:], "again": again[1:], "after": after[1:], "new_cells": len(new),
                       "new_saving": sum(new)}
    if state:
        return out, (nodes, R, N, U, tot, cap)
    return out


CAPS = (1, 2, 3, 4, 6, 8, 16, None)
PRICES = (("the price", {}), ("half", {"shift": 1}), ("a quarter", {"shift": 2}), ("an eighth", {"shift": 3}),
          ("heard twice", {"second": True}))


def one(job):
    name, raw = job
    n = len(raw)
    out = {"name": name, "n": n}
    out["caps"] = {str(c): economy(raw, cap=c) for c in CAPS}
    out["shared"] = economy(raw, shared=True)
    out["turnover"] = economy(raw, turnover=True)
    out["chain"] = economy(raw, chain=True)
    out["price"] = {}
    for label, kw in PRICES:
        out["price"][label] = {"door": economy(raw, cap=16, **kw), "chain": economy(raw, cap=16, chain=True, **kw)}
    out["shared second"] = economy(raw, cap=16, shared=True, second=True, chain=True)
    out["xz"] = 8 * len(lzma.compress(raw, preset=9 | lzma.PRESET_EXTREME)) / n
    out["bzip2"] = 8 * len(bz2.compress(raw, 9)) / n
    return out


def one_price(job):
    """What the price of founding is paid in: hearings or saved code length. Depth capped at 16, one door."""
    name, raw = job
    n = len(raw)
    out = {"name": name, "n": n, "hearings": {}, "kept": {}, "saved": {}}
    for label, kw in PRICES:
        out["hearings"][label] = economy(raw, cap=16, **kw)
        out["kept"][label] = economy(raw, cap=16, keep=True, **kw)
    for label, kw in PRICES[:4]:
        out["saved"][label] = economy(raw, cap=16, saving=True, **kw)
    out["saved"]["one bit"] = economy(raw, cap=16, saving=True, second=True)
    out["all"] = economy(raw, cap=16, keep=True, second=True, turnover=True)
    out["xz"] = 8 * len(lzma.compress(raw, preset=9 | lzma.PRESET_EXTREME)) / n
    out["bzip2"] = 8 * len(bz2.compress(raw, 9)) / n
    return out


def price_report(args, S, names):
    with Pool(args.jobs) as pool:
        res = pool.map(one_price, [(nm, S[nm]) for nm in names])
    rep = [f"# What the price of founding is paid in\n\nStreams of at most {args.octets} octets, each heard once and in "
           "order; depth capped at 16; every cell heard at one door. Cells founded ; bits an octet."]
    for key, title in (("hearings", "Paid in hearings, the cell founded empty"),
                       ("kept", "Paid in hearings, the cell founded with the counts it kept as a candidate"),
                       ("saved", "Paid in saved code length (bits), the cell founded with its counts")):
        labels = list(res[0][key])
        rep.append(f"\n## {title}\n\n| Stream | " + " | ".join(lb[0].upper() + lb[1:] for lb in labels) +
                   " |\n| --- |" + " --- |" * len(labels))
        for r in res:
            rep.append(f"| {r['name']} | " + " | ".join(f"{r[key][lb]['cells']} ; {r[key][lb]['bits']:.3f}"
                                                      for lb in labels) + " |")
    rep.append("\n## The whole stack beside the baselines\n\nCells founded the second time they are heard, with their "
               "counts, and the counts of the last 2^j octets for every j, all at one door.\n\n| Stream | Cells | "
               "Bits an octet | xz | bzip2 | Against the better baseline |\n| --- | ---: | ---: | ---: | ---: | ---: |")
    for r in res:
        best = min(r["xz"], r["bzip2"])
        rep.append(f"| {r['name']} | {r['all']['cells']} | {r['all']['bits']:.3f} | {r['xz']:.3f} | {r['bzip2']:.3f} | "
                   f"{100 * (r['all']['bits'] / best - 1):+.1f}% |")
    (args.out / "price.md").write_text("\n".join(rep) + "\n", encoding="utf-8")
    (args.out / "price.json").write_text(json.dumps(res, indent=1), encoding="utf-8")
    print("\n".join(rep))


KEEP = (("the price", {}), ("half", {"found_shift": 1}), ("a quarter", {"found_shift": 2}),
        ("an eighth", {"found_shift": 3}), ("one bit", {"found_bits": 1.0}))
WEIGH = (0, -3)
CLOCK = (-4, -3, -2, -1, 0, 1)


def one_turn(job):
    name, raw = job
    out = {"name": name, "n": len(raw), "keep": {}, "weigh": {}, "budget": {}, "clock": {}}
    for label, kw in KEEP:
        out["keep"][label] = turning(raw, **kw)
    for m in WEIGH:
        out["weigh"][str(m)] = turning(raw, found_bits=1.0, weigh=m)
    for m in CLOCK:
        out["clock"][str(m)] = turning(raw, found_bits=1.0, clock=m)
    for B in (4096, 16384, 65536):
        for pol in ("saving", "stale"):
            out["budget"][f"{B} {pol}"] = turning(raw, found_bits=1.0, budget=B, policy=pol)
    return out


PHI = 0.6180339887498949


def write(x, st, length=8192, lead=64):
    """Write from the economy as it stands, with nothing learned while writing. The octet written is the one at
    the point ((i + 1)^2 x 0.618...) mod 1 of the share dealt, the octets taken in order: a fixed sequence, no
    draw and no seed."""
    nodes, R, N, U, tot, cap = st
    out = bytearray(x[-lead:])
    for i in range(length):
        t = len(out)
        says = []
        total = 0.0
        d = 1
        while d <= cap and d <= t:
            node = nodes.get(bytes(out[t - d:t]))
            if node is None:
                break
            nn = node[0]
            if nn:
                key = (d, nn.bit_length())
                r = (R.get(key, 0.0) + 1.0) / (N.get(key, 0.0) + 2.0)
                says.append((r / nn, node[1]))
                total += r
            d += 1
        kb = (0, len(says))
        r0 = (R.get(kb, 0.0) + 1.0) / (N.get(kb, 0.0) + 2.0)
        total += r0
        w0 = r0 / tot
        p = [w0 * u for u in U]
        for w, succ in says:
            for b, c in succ.items():
                p[b] += w * c
        point = (((i + 1) * (i + 1) * PHI) % 1.0) * total
        acc = 0.0
        pick = 255
        for b in range(256):
            acc += p[b]
            if acc >= point:
                pick = b
                break
        out.append(pick)
    return bytes(out[lead:])


def written(x, w, grams, vocab):
    """Readings of a write: words that were heard, octets inside a verbatim copy of 24 or more, octets inside a
    repeat of the last 16 within the last 256 written."""
    toks = w.split()
    real = sum(1 for tk in toks if tk in vocab) / max(1, len(toks))
    kinds = len(set(toks)) / max(1, len(toks))
    cov = bytearray(len(w))
    for i in range(len(w) - 23):
        if w[i:i + 24] in grams:
            cov[i:i + 24] = b"\x01" * 24
    loop = 0
    for i in range(32, len(w) - 15):
        if w.find(w[i:i + 16], max(0, i - 256), i + 15) != -1:
            loop += 1
    return {"real": real, "kinds": kinds, "copied": sum(cov) / len(w), "looped": loop / max(1, len(w) - 47),
            "words": len(toks)}


RATES = (("kept, at one bit", {"found_bits": 1.0}), ("kept, at the price", {}),
         ("ratio a half", {"found_bits": 1.0, "horizon": 1}), ("a quarter", {"found_bits": 1.0, "horizon": 2}),
         ("an eighth", {"found_bits": 1.0, "horizon": 3}), ("a 16th", {"found_bits": 1.0, "horizon": 4}),
         ("a 32nd", {"found_bits": 1.0, "horizon": 5}), ("a 64th", {"found_bits": 1.0, "horizon": 6}))


def one_self(job):
    name, raw = job
    return {"name": name, "self": turning(raw, found_bits=1.0, self_rate=True),
            "kept": turning(raw, found_bits=1.0)}


def self_report(args, S, names):
    with Pool(args.jobs) as pool:
        res = pool.map(one_self, [(nm, S[nm]) for nm in names])
    words = {0: "none", 1: "a half", 2: "a quarter", 3: "an eighth", 4: "a 16th", 5: "a 32nd", 6: "a 64th"}
    rep = [f"# The economy setting its own ratio\n\nStreams of at most {args.octets} octets. Founded at one bit saved. "
           "At each doubling of the octets heard the economy reads which silences were less likely than not to end "
           "before the stream doubled, and dissolves at the shortest such silence until the next doubling.",
           "\n| Stream | Ratio chosen at each doubling, from 2048 octets on | Mean cells alive ; bits an octet | "
           "Everything kept | Dissolved | Founded again |\n| --- | --- | --- | --- | ---: | ---: |"]
    for r in res:
        e, kp = r["self"], r["kept"]
        rep.append(f"| {r['name']} | " + ", ".join(words[k] for k in e["chosen"]) +
                   f" | {e['mean_cells']:.0f} ; {e['bits']:.3f} | {kp['mean_cells']:.0f} ; {kp['bits']:.3f} | "
                   f"{e['dissolved']} | {e['refounded']} |")
    (args.out / "self.md").write_text("\n".join(rep) + "\n", encoding="utf-8")
    (args.out / "self.json").write_text(json.dumps(res, indent=1), encoding="utf-8")
    print("\n".join(rep))


def one_rate(job):
    name, raw = job
    out = {"name": name, "n": len(raw), "write": {}, "sample": {}}
    grams = {raw[i:i + 24] for i in range(len(raw) - 23)}
    vocab = set(raw.split())
    for label, kw in RATES:
        res, st = turning(raw, state=True, snap=(label == "kept, at one bit"), **kw)
        w = write(raw, st)
        res["written"] = written(raw, w, grams, vocab)
        out["write"][label] = res
        out["sample"][label] = w[:240].decode("utf-8", "replace")
    return out


def rate_report(args, S, names):
    with Pool(args.jobs) as pool:
        res = pool.map(one_rate, [(nm, S[nm]) for nm in names])
    rep = [f"# A rate for the growth of cells, read on something other than code length\n\nStreams of at most "
           f"{args.octets} octets."]
    rep.append("\n## Is a silent cell heard again before the stream doubles?\n\nCells founded at one bit saved and "
               "kept. At half the stream each cell's silence is noted, as a share of the octets heard then. By that "
               "silence: the cells, the share of them heard again in the second half, and what each saved there on "
               "the mean (bits). Last, the cells founded in the second half and what each saved.\n\n| Stream | "
               "Silent more than a half | a quarter | an eighth | a 16th | a 32nd | a 64th | less | Founded in the "
               "second half |\n| --- | --- | --- | --- | --- | --- | --- | --- | --- |")
    for r in res:
        sn = r["write"]["kept, at one bit"]["snap"]
        cells = []
        for i in range(7):
            c = sn["cells"][i]
            cells.append(f"{c} ; {sn['again'][i] / c:.2f} ; {sn['after'][i] / c:.1f}" if c else "-")
        rep.append(f"| {r['name']} | " + " | ".join(cells) +
                   f" | {sn['new_cells']} ; {sn['new_saving'] / max(1, sn['new_cells']):.1f} |")
    rep.append("\n## What it writes at each rate\n\n8192 octets written from the economy as it stands at the end, "
               "after the last 64 octets heard, nothing learned while writing. Mean cells alive ; bits an octet "
               "while hearing ; then of the write: words that were heard, octets inside a verbatim copy of 24 or "
               "more, octets inside a repeat.\n\n| Stream | " + " | ".join(lb[0].upper() + lb[1:] for lb, _ in RATES) +
               " |\n| --- |" + " --- |" * len(RATES))
    for r in res:
        cells = []
        for lb, _ in RATES:
            e = r["write"][lb]
            wv = e["written"]
            cells.append(f"{e['mean_cells']:.0f} ; {e['bits']:.3f} ; {wv['real']:.2f} ; {wv['copied']:.2f} ; "
                         f"{wv['looped']:.2f}")
        rep.append(f"| {r['name']} | " + " | ".join(cells) + " |")
    rep.append("\n## The first 240 octets written\n")
    for r in res:
        for lb in ("kept, at one bit", "an eighth", "a 64th"):
            rep.append(f"**{r['name']}, {lb}:** `{r['sample'][lb]!r}`\n")
    (args.out / "rate.md").write_text("\n".join(rep) + "\n", encoding="utf-8")
    (args.out / "rate.json").write_text(json.dumps(res, indent=1), encoding="utf-8")
    print("\n".join(rep))


HORIZON = (1, 2, 3, 4, 5, 6, 7)
FOUND = (("an eighth", 3), ("a quarter", 2), ("half", 1))


def one_why(job):
    name, raw = job
    out = {"name": name, "n": len(raw)}
    out["gaps"] = turning(raw, found_bits=1.0, gaps=True)
    out["grid"] = {}
    for label, sh in FOUND:
        for k in (1, 2, 3, 4):
            out["grid"][f"{label} {k}"] = turning(raw, found_shift=sh, horizon=k)
    out["growing"] = {str(c): turning(raw, found_bits=1.0, budget_shift=c) for c in (4, 5, 6, 7)}
    out["flat"] = {label: turning(raw, found_shift=sh, budget=16384, policy="stale") for label, sh in FOUND[:2]}
    out["memory"] = {}
    for k in (2, 3, 4, 5, 6):
        out["memory"][f"one bit {k}"] = turning(raw, found_bits=1.0, horizon=k, memory=0.0)
    for k in (2, 3, 4, 5):
        out["memory"][f"an eighth {k}"] = turning(raw, found_shift=3, horizon=k, memory=0.0)
    return out


def why_report(args, S, names):
    with Pool(args.jobs) as pool:
        res = pool.map(one_why, [(nm, S[nm]) for nm in names])
    rep = [f"# Why the rules without a cap lose where they lose\n\nStreams of at most {args.octets} octets."]
    rep.append("\n## Where the saving is earned, by the silence before it\n\nCells founded at one bit saved and kept. "
               "Each hearing of a founded cell is placed by the silence before it, as a share of the octets heard "
               "then. The share of all that founded cells saved, and of their hearings.\n\n| Stream | Saved after a "
               "silence of more than a half | a quarter to a half | an eighth to a quarter | a 16th to an eighth | "
               "less than a 16th | All after more than an eighth | Hearings after more than an eighth |\n"
               "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
    for r in res:
        gs, gn = r["gaps"]["gap_saving"], r["gaps"]["gap_hearings"]
        tot, ntot = sum(gs), sum(gn)
        rep.append(f"| {r['name']} | " + " | ".join(f"{gs[i] / tot:.3f}" for i in range(4)) +
                   f" | {sum(gs[4:]) / tot:.3f} | {sum(gs[:3]) / tot:.3f} | {sum(gn[:3]) / ntot:.3f} |")
    rep.append("\n## What a cell remembers, when it returns\n\nThe same run. A cell returns when it is heard after a "
               "silence of more than an eighth of the octets heard. From its first return, what its whole counts "
               "saved is set beside what the counts heard since its last return would have saved alone.\n\n| Stream | "
               "Share of all saving earned by cells that have returned | What their whole counts saved over fresh "
               "counts, as a share of all saving | Bits an octet that is |\n| --- | ---: | ---: | ---: |")
    for r in res:
        g = r["gaps"]
        rep.append(f"| {r['name']} | {g['returned_full'] / g['saving']:.3f} | "
                   f"{(g['returned_full'] - g['returned_fresh']) / g['saving']:.3f} | "
                   f"{(g['returned_full'] - g['returned_fresh']) / (r['n'] - 1):.4f} |")
    rep.append("\n## A probe whose budget grows with the stream\n\nFounded at one bit saved; past the octets heard "
               "over 2^c cells, the longest unheard are dissolved. Mean cells alive ; bits an octet.\n\n| Stream | " +
               " | ".join(f"c = {c}" for c in (4, 5, 6, 7)) + " |\n| --- | --- | --- | --- | --- |")
    for r in res:
        rep.append(f"| {r['name']} | " + " | ".join(
            f"{r['growing'][str(c)]['mean_cells']:.0f} ; {r['growing'][str(c)]['bits']:.3f}" for c in (4, 5, 6, 7)) + " |")
    keys = list(res[0]["grid"])
    rep.append("\n## The price of founding and the ratio of dissolution together\n\nFounded at a share of the price in "
               "saved code length; dissolved when unheard for more than 2^-k of the octets heard. Mean cells alive ; "
               "bits an octet.\n\n| Stream | " + " | ".join(f"{kk.rsplit(' ', 1)[0]}, k = {kk.rsplit(' ', 1)[1]}"
                                                       for kk in keys) + " |\n| --- |" + " --- |" * len(keys))
    for r in res:
        rep.append(f"| {r['name']} | " + " | ".join(
            f"{r['grid'][kk]['mean_cells']:.0f} ; {r['grid'][kk]['bits']:.3f}" for kk in keys) + " |")
    rep.append("\n## The flat probe with a dearer founding\n\nA budget of 16384, the longest unheard dissolved. Mean "
               "cells alive ; bits an octet.\n\n| Stream | Founded at an eighth of the price | a quarter |\n"
               "| --- | --- | --- |")
    for r in res:
        rep.append(f"| {r['name']} | " + " | ".join(
            f"{r['flat'][lb]['mean_cells']:.0f} ; {r['flat'][lb]['bits']:.3f}" for lb, _ in FOUND[:2]) + " |")
    mk = list(res[0]["memory"])
    rep.append("\n## Dissolved for silence unless what it remembers holds\n\nThe rule of one ratio, with a cell spared "
               "when its whole counts have saved more than its fresh counts would have since it first returned. "
               "Founded at one bit saved, or at an eighth of the price; k is the ratio. Mean cells alive ; bits an "
               "octet ; times a cell was spared.\n\n| Stream | " + " | ".join(f"{kk.rsplit(' ', 1)[0]}, k = "
                                                                          f"{kk.rsplit(' ', 1)[1]}" for kk in mk) +
               " |\n| --- |" + " --- |" * len(mk))
    for r in res:
        rep.append(f"| {r['name']} | " + " | ".join(
            f"{r['memory'][kk]['mean_cells']:.0f} ; {r['memory'][kk]['bits']:.3f} ; {r['memory'][kk]['spared']}"
            for kk in mk) + " |")
    (args.out / "why.md").write_text("\n".join(rep) + "\n", encoding="utf-8")
    (args.out / "why.json").write_text(json.dumps(res, indent=1), encoding="utf-8")
    print("\n".join(rep))


def one_horizon(job):
    name, raw = job
    return {"name": name, "horizon": {str(k): turning(raw, found_bits=1.0, horizon=k) for k in HORIZON}}


def horizon_report(args, S, names):
    with Pool(args.jobs) as pool:
        res = pool.map(one_horizon, [(nm, S[nm]) for nm in names])
    rep = [f"# Dissolution by one ratio\n\nStreams of at most {args.octets} octets. Founded at one bit saved; a cell "
           "with nothing founded beneath it is dissolved when it has not been heard for more than 2^-k of the "
           "octets heard so far. Mean cells alive ; bits an octet ; cells founded again after being dissolved.",
           "\n| Stream | " + " | ".join(f"k = {k}" for k in HORIZON) + " |\n| --- |" + " --- |" * len(HORIZON)]
    for r in res:
        rep.append(f"| {r['name']} | " + " | ".join(
            f"{r['horizon'][str(k)]['mean_cells']:.0f} ; {r['horizon'][str(k)]['bits']:.3f} ; "
            f"{r['horizon'][str(k)]['refounded']}" for k in HORIZON) + " |")
    (args.out / "horizon.md").write_text("\n".join(rep) + "\n", encoding="utf-8")
    (args.out / "horizon.json").write_text(json.dumps(res, indent=1), encoding="utf-8")
    print("\n".join(rep))


def turn_report(args, S, names):
    with Pool(args.jobs) as pool:
        res = pool.map(one_turn, [(nm, S[nm]) for nm in names])
    rep = [f"# Dissolution\n\nStreams of at most {args.octets} octets, each heard once and in order; depth capped at 16; "
           "one door; a candidate keeps its counts and is founded by what it would have saved. Mean cells alive over "
           "the stream ; bits an octet."]
    rep.append("\n## Founded dear and kept\n\nNo cell is dissolved; the price of founding, in bits of saved code "
               "length, is lowered.\n\n| Stream | " + " | ".join(lb[0].upper() + lb[1:] for lb, _ in KEEP) +
               " |\n| --- |" + " --- |" * len(KEEP))
    for r in res:
        rep.append(f"| {r['name']} | " + " | ".join(f"{r['keep'][lb]['mean_cells']:.0f} ; {r['keep'][lb]['bits']:.3f}"
                                                  for lb, _ in KEEP) + " |")
    rep.append("\n## Founded cheap and dissolved by its own clock\n\nFounded at one bit saved. A cell with nothing "
               "beneath it is dissolved when its silence, in its own return times, is evidence past the price times "
               "2^m that it no longer returns.\n\n| Stream | " + " | ".join(f"m = {m}" for m in CLOCK) +
               " |\n| --- |" + " --- |" * len(CLOCK))
    for r in res:
        rep.append(f"| {r['name']} | " + " | ".join(
            f"{r['clock'][str(m)]['mean_cells']:.0f} ; {r['clock'][str(m)]['bits']:.3f}" for m in CLOCK) + " |")
    rep.append("\nOf the cells founded under m = 0: dissolved, and founded again after being dissolved.\n\n| Stream | "
               "Founded | Dissolved | Founded again | Alive at the end | Peak alive |\n| --- | ---: | ---: | ---: | ---: | "
               "---: |")
    for r in res:
        e = r["clock"]["0"]
        rep.append(f"| {r['name']} | {e['founded']} | {e['dissolved']} | {e['refounded']} | {e['final']} | "
                   f"{e['peak']} |")
    rep.append("\n## A first rule that failed: weighed as its age doubles\n\nFounded at one bit saved. A cell with "
               "nothing beneath it is dissolved when the last half of its life (in octets of the stream) saved less "
               "than the price at its age times 2^m.\n\n| Stream | " + " | ".join(f"m = {m}" for m in WEIGH) +
               " |\n| --- |" + " --- |" * len(WEIGH))
    for r in res:
        rep.append(f"| {r['name']} | " + " | ".join(
            f"{r['weigh'][str(m)]['mean_cells']:.0f} ; {r['weigh'][str(m)]['bits']:.3f}" for m in WEIGH) + " |")
    keys = list(res[0]["budget"])
    rep.append("\n## A fixed budget, as a probe\n\nFounded at one bit saved; past the budget, the cells that saved "
               "least since the last sweep, or were heard longest ago, are dissolved.\n\n| Stream | " +
               " | ".join(keys) + " |\n| --- |" + " --- |" * len(keys))
    for r in res:
        rep.append(f"| {r['name']} | " + " | ".join(
            f"{r['budget'][k]['mean_cells']:.0f} ; {r['budget'][k]['bits']:.3f}" for k in keys) + " |")
    (args.out / "dissolve.md").write_text("\n".join(rep) + "\n", encoding="utf-8")
    (args.out / "dissolve.json").write_text(json.dumps(res, indent=1), encoding="utf-8")
    print("\n".join(rep))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("out", type=Path)
    ap.add_argument("--data", type=Path, required=True)
    ap.add_argument("--octets", type=int, default=1 << 20)
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--price", action="store_true", help="only: what the price of founding is paid in")
    ap.add_argument("--dissolve", action="store_true", help="only: dissolution")
    ap.add_argument("--horizon", action="store_true", help="only: dissolution by one ratio")
    ap.add_argument("--why", action="store_true", help="only: why the rules without a cap lose where they lose")
    ap.add_argument("--rate", action="store_true", help="only: a rate for the growth of cells, not by code length")
    ap.add_argument("--self", dest="self_", action="store_true", help="only: the economy setting its own ratio")
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    S = P.streams(args.data, args.octets)
    names = ("speech", "prose", "math", "python", "c", "lean")
    if args.price:
        price_report(args, S, names)
        return
    if args.dissolve:
        turn_report(args, S, names)
        return
    if args.horizon:
        horizon_report(args, S, names)
        return
    if args.why:
        why_report(args, S, names)
        return
    if args.rate:
        rate_report(args, S, names)
        return
    if args.self_:
        self_report(args, S, names)
        return
    with Pool(args.jobs) as pool:
        res = pool.map(one, [(nm, S[nm]) for nm in names])
    rep = [f"# The depth of the cell economy\n\nStreams of at most {args.octets} octets, each heard once and in order."]
    rep.append("\n## Depth\n\nBits an octet with the depth of a cell capped, and uncapped.\n\n| Stream | Depth 1 | 2 | 3 | "
               "4 | 6 | 8 | 16 | Uncapped | xz | bzip2 |\n| --- |" + " ---: |" * 10)
    for r in res:
        rep.append(f"| {r['name']} | " + " | ".join(f"{r['caps'][str(c)]['bits']:.3f}" for c in CAPS) +
                   f" | {r['xz']:.3f} | {r['bzip2']:.3f} |")
    rep.append("\n## The economy uncapped\n\n| Stream | Cells founded | Deepest | Mean depth of the deepest cell that "
               "speaks | Bits an octet | Founded by shared count: cells | bits | With turnover at every place: bits | "
               "Heard one over another (the twin): bits |\n| --- |" + " ---: |" * 8)
    for r in res:
        u = r["caps"]["None"]
        rep.append(f"| {r['name']} | {u['cells']} | {u['deepest']} | {u['mean_depth']:.2f} | {u['bits']:.3f} | "
                   f"{r['shared']['cells']} | {r['shared']['bits']:.3f} | {r['turnover']['bits']:.3f} | "
                   f"{r['chain']['bits']:.3f} |")
    rep.append("\n## The price of founding\n\nDepth capped at 16. The price is the binary places of the octets heard; "
               "then half, a quarter and an eighth of it; then a candidate founded the second time it is heard. For "
               "each: cells founded, mean depth of the deepest cell that speaks, and bits an octet heard at one door "
               "; heard one over another.\n\n| Stream | " + " | ".join(lb[0].upper() + lb[1:] for lb, _ in PRICES) +
               " | Heard twice and shared, one over another | xz | bzip2 |\n| --- |" + " --- |" * (len(PRICES) + 1) +
               " ---: | ---: |")
    for r in res:
        cells = []
        for lb, _ in PRICES:
            e = r["price"][lb]
            cells.append(f"{e['door']['cells']} ; {e['door']['mean_depth']:.1f} ; {e['door']['bits']:.3f} ; "
                         f"{e['chain']['bits']:.3f}")
        ss = r["shared second"]
        rep.append(f"| {r['name']} | " + " | ".join(cells) + f" | {ss['cells']} ; {ss['mean_depth']:.1f} ; "
                   f"{ss['bits']:.3f} | {r['xz']:.3f} | {r['bzip2']:.3f} |")
    (args.out / "report.md").write_text("\n".join(rep) + "\n", encoding="utf-8")
    (args.out / "numbers.json").write_text(json.dumps(res, indent=1), encoding="utf-8")
    print("\n".join(rep))


if __name__ == "__main__":
    main()
