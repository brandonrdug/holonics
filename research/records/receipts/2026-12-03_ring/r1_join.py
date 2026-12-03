#!/usr/bin/env python3
"""R1's founding, stage 2: the ring read through the join on her own face, place by place, as ring.rs's scan reads it (a ruler, floats).

usage: r1_join.py INIT.pt OUT.pt [--steps N] [--fit] [--decay W T] REGION=TABLE:RING_PARTS:KIND_PARTS[,KIND_PARTS...] ...

A region's passages are rebuilt from its table (the prompt, then the reference) through the codec; its compared places are the
reference's places, with her face (`read-kind-parts`' codes) and her read there; the figures, the phantoms and the stores follow
`RingRows::scan` line for line. At every compared place each candidate's term L(a) = sum_q log2(q <P_a, Q>) (the close's from the
density as it stands, none where the place opens a figure), the gate g read there, z(a) = log2(1 - g + g 2^L(a)), and her joined
code -log2 p'(x), p' proportional to p 2^z. Rows alternate between the fitted half and the held half; --fit descends the joined code on
the fitted half from INIT and reads both halves every 25 steps.
"""
import collections
import math
import sys
import time

import numpy as np
import torch

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from r1_fit import RINGS, UNITS, STRIDE_AT, ADDR_AT, STORES, SLOTS, GATE, LN2, A, D, Ring  # noqa: E402

GROUND, MARK = 4, 1
GATE_BIAS = None
VERBOSE = '--verbose' in sys.argv
GATE_ONLY = '--gate-only' in sys.argv
torch.set_default_dtype(torch.float64)


def codec_inverse(path):
    perm = [int(t) for t in open(path).read().split("\n")[1].split()]
    return {b: k for k, b in enumerate(perm)}


def unescape(s):
    return s.replace("\\n", "\n").replace("\\t", "\t")


def rows_of(table, ring_parts, kinds, inv):
    """Per row: classes at every place, the compared places with x, her log2 p and her read, and the reads at prompt figures' starts."""
    prompts = {}
    for line in open(table, encoding="latin1"):
        w = line.rstrip("\n").split("\t")
        prompts[w[0]] = unescape(w[1])
    first_reads, refbeg, figcls = {}, {}, collections.defaultdict(dict)
    for line in open(ring_parts):
        w = line.rstrip("\n").split("\t")
        lab, first = w[0], int(w[2])
        refbeg[lab] = int(w[4])
        first_reads[(lab, first)] = np.array(w[7].split(), dtype=np.float64) / 65536.0
        figcls[lab][first] = [int(c) for c in w[5].split()]
    comp = collections.defaultdict(list)
    for path in kinds:
        for line in open(path):
            w = line.rstrip("\n").split("\t")
            codes = np.array(w[3].split(), dtype=np.float64) / 2.0 ** 20
            comp[w[0]].append((int(w[1]), int(w[2]), -codes, np.array(w[-1].split(), dtype=np.float64) / 65536.0))
    rows = []
    bad = 0
    for lab in sorted(comp):
        if lab not in refbeg or lab not in prompts:
            continue
        pl = sorted(comp[lab], key=lambda e: e[0])
        rb = refbeg[lab]
        prompt = [inv[b] for b in prompts[lab].encode("latin1")]
        if len(prompt) != rb:
            bad += 1
            continue
        classes = prompt + [x for _, x, _, _ in pl]
        ok = all(classes[f:f + len(c)] == c for f, c in figcls[lab].items())
        if not ok:
            bad += 1
            continue
        reads = {f: r for (l, f), r in first_reads.items() if l == lab}
        for off, x, lp, r in pl:
            reads[rb + off] = r
        rows.append((lab, classes, {rb + off: (x, lp) for off, x, lp, _ in pl}, reads))
    return rows, bad


class Built:
    """A region's scan, as tensors: the figures (phantoms included) and the compared places."""

    def __init__(self, rows):
        figs = []  # (read, classes, stores [4 global ids or -1], store classes)
        comp = []  # (figure, opens, k, x, log2 p, read)
        for lab, classes, her, reads in rows:
            stores, open_f = [], None
            local = {}  # global id -> its classes so far (for the store class)
            for t, c in enumerate(classes):
                if t in her:
                    if open_f is not None:
                        f, opens = open_f, False
                    else:
                        f = self.opened(figs, reads, t, stores, local)
                        opens = True
                    k = len(local[f])
                    x, lp = her[t]
                    comp.append((f, opens, k, x, lp, reads[t]))
                if c in (GROUND, MARK):
                    if open_f is not None:
                        stores.append(open_f)
                        if len(stores) > STORES:
                            stores.pop(0)
                        open_f = None
                    if c == MARK:
                        stores.clear()
                    continue
                if open_f is None:
                    if t in her and comp[-1][1]:
                        open_f = comp[-1][0]
                    else:
                        open_f = self.opened(figs, reads, t, stores, local)
                local[open_f].append(c)
            for f, cl in local.items():
                figs[f] = (figs[f][0], cl, figs[f][2], figs[f][3])
        self.F = len(figs)
        self.lmax = max(1, max(len(f[1]) for f in figs))
        cls = np.zeros((self.F, self.lmax), dtype=np.int64)
        lens = np.array([len(f[1]) for f in figs])
        for i, f in enumerate(figs):
            cls[i, :len(f[1])] = f[1]
        self.cls = torch.tensor(cls)
        self.active = [torch.tensor(np.nonzero(lens > t)[0]) for t in range(self.lmax)]
        self.read = torch.tensor(np.stack([f[0] for f in figs]))
        self.stores = torch.tensor([f[2] for f in figs])
        self.store_cls = torch.tensor([[(figs[s][1][-1] if s >= 0 and figs[s][1] else -1) for s in f[2]] for f in figs])
        self.cf = torch.tensor([c[0] for c in comp])
        self.copens = torch.tensor([c[1] for c in comp])
        self.ck = torch.tensor([c[2] for c in comp])
        self.cx = torch.tensor([c[3] for c in comp])
        lp = torch.tensor(np.stack([c[4] for c in comp]))
        self.clogp = lp - torch.logsumexp(lp * LN2, 1, keepdim=True) / LN2  # her face, normalized, in bits
        self.cread = torch.tensor(np.stack([c[5] for c in comp]))
        self.N = len(comp)
        # a ruler's tag of each compared place: a record's answer (its figure follows a '=' figure), at its last symbol, an earlier
        # one, or the close after it; everything else
        tags = []
        for (f, opens, k, x, _, _) in comp:
            ans = (not opens or True) and figs[f][2][0] >= 0 and figs[figs[f][2][0]][1] == [33] and len(figs[f][1]) > 0
            if not ans:
                tags.append("other")
            elif x in (GROUND, MARK):
                tags.append("answer: close" if not opens else "other")
            elif k == len(figs[f][1]) - 1:
                tags.append("answer: last")
            else:
                tags.append("answer: earlier")
        self.tags = np.array(tags)

    @staticmethod
    def opened(figs, reads, t, stores, local):
        held = [stores[len(stores) - 1 - i] if len(stores) > i else -1 for i in range(STORES)]
        figs.append((reads.get(t, np.zeros(D)), [], held, None))
        local[len(figs) - 1] = []
        return len(figs) - 1


def joined(model, b, idx=None):
    """Her joined code and her own code at the compared places idx, in bits; and the gate there."""
    h = model.heads(b.read)
    # every figure's densities after each of its places, [F, lmax + 1, q] per ring
    pref = []
    for ri, q in enumerate(RINGS):
        beta = Ring.soft2(h[:, STRIDE_AT[ri]:STRIDE_AT[ri] + len(UNITS[ri])])
        K = Ring.soft2(model.kern[:, model.kat[ri]:model.kat[ri] + q])
        P = torch.zeros(b.F, q)
        P[:, 0] = 1.0
        hist = [P]
        for t in range(b.lmax):
            act = b.active[t]
            M = (P[act][:, model.inv[ri]] * beta[act][:, :, None]).sum(1)
            Kc = K[b.cls[act, t]][:, model.circ[ri]]
            P = P.index_put((act,), torch.einsum("nu,nru->nr", M, Kc))
            hist.append(P)
        pref.append(torch.stack(hist, 1))
    closed = [pref[ri][torch.arange(b.F), _lens(b)] for ri in range(len(RINGS))]
    allf = torch.arange(b.F)
    Qs, _, _ = model.predicted(_RegionView(b, closed), h, closed, allf)
    if idx is None:
        idx = torch.arange(b.N)
    f, k, opens, x = b.cf[idx], b.ck[idx], b.copens[idx], b.cx[idx]
    hc = b.cread[idx] @ model.W.T + model.c
    gl = hc[:, GATE]
    Lnon = 0.0
    Lclose = 0.0
    for ri, q in enumerate(RINGS):
        beta = Ring.soft2(h[f][:, STRIDE_AT[ri]:STRIDE_AT[ri] + len(UNITS[ri])])
        Pb = pref[ri][f, k]
        M = (Pb[:, model.inv[ri]] * beta[:, :, None]).sum(1)
        Q = Qs[ri][f]
        shift = torch.tensor([[(u + d) % q for u in range(q)] for d in range(q)])
        C = torch.einsum("nu,ndu->nd", M, Q[:, shift])
        K = Ring.soft2(model.kern[:, model.kat[ri]:model.kat[ri] + q])
        Lnon = Lnon + torch.log2((q * C @ K.T).clamp(min=1e-300))
        Lclose = Lclose + torch.log2((q * (Pb * Q).sum(1)).clamp(min=1e-300))
    Lclose = torch.where(opens, torch.zeros_like(Lclose), Lclose)
    L = Lnon.clone()
    L[:, GROUND] = Lclose
    L[:, MARK] = Lclose
    lg = torch.nn.functional.logsigmoid(gl * LN2)[:, None]
    l1g = torch.nn.functional.logsigmoid(-gl * LN2)[:, None]
    z = torch.logaddexp(l1g + torch.zeros_like(L), lg + L * LN2) / LN2
    logits = b.clogp[idx] + z
    code = -(logits.gather(1, x[:, None]).squeeze(1) - torch.logsumexp(logits * LN2, 1) / LN2)
    her = -b.clogp[idx].gather(1, x[:, None]).squeeze(1)
    return code, her, torch.sigmoid(gl * LN2), L.gather(1, x[:, None]).squeeze(1)


def _lens(b):
    if not hasattr(b, "_lens"):
        L = torch.zeros(b.F, dtype=torch.long)
        for t, act in enumerate(b.active):
            L[act] = t + 1
        b._lens = L
    return b._lens


class _RegionView:
    def __init__(self, b, closed):
        self.stores, self.store_cls = b.stores, b.store_cls


def main():
    args = sys.argv[1:]
    steps, fit = 300, False
    wdec, tdec = 1e-2, 1e-3
    if "--verbose" in args:
        args.remove("--verbose")
    if "--gate-only" in args:
        args.remove("--gate-only")
    if "--steps" in args:
        i = args.index("--steps"); steps = int(args[i + 1]); del args[i:i + 2]
    if "--fit" in args:
        args.remove("--fit"); fit = True
    if "--decay" in args:
        i = args.index("--decay"); wdec, tdec = float(args[i + 1]), float(args[i + 2]); del args[i:i + 3]
    if "--threads" in args:
        i = args.index("--threads"); torch.set_num_threads(int(args[i + 1])); del args[i:i + 2]
    global GATE_BIAS
    if "--gate-bias" in args:
        i = args.index("--gate-bias"); GATE_BIAS = float(args[i + 1]); del args[i:i + 2]
    init, out = args[0], args[1]
    inv = None
    regions = {}
    for spec in args[2:]:
        name, rest = spec.split("=", 1)
        codec, table, ring_parts, kinds = rest.split(":")
        inv = codec_inverse(codec)
        rows, bad = rows_of(table, ring_parts, kinds.split(","), inv)
        halves = [[r for i, r in enumerate(rows) if i % 2 == h] for h in (0, 1)]
        regions[name] = [Built(hv) for hv in halves]
        print(f"{name}: {len(rows)} rows ({bad} refused), places {regions[name][0].N} fitted / {regions[name][1].N} held", flush=True)
    model = Ring(1)
    if init != "zero":
        model.load_state_dict(torch.load(init))
    if GATE_BIAS is not None:
        with torch.no_grad():
            model.W[GATE].zero_()
            model.c[GATE] = GATE_BIAS

    def read(tag):
        with torch.no_grad():
            parts = []
            for name, hv in regions.items():
                for h, b in zip(("fit", "held"), hv):
                    code, her, g, Lx = joined(model, b)
                    parts.append(f"{name}/{h} {her.mean():.4f}->{code.mean():.4f} (gate {g.mean():.2f})")
                    if VERBOSE:
                        for tg in ("answer: earlier", "answer: last", "answer: close", "other"):
                            m = torch.tensor(b.tags == tg)
                            if m.sum() > 0:
                                parts.append(f"  {name}/{h} {tg} ({int(m.sum())}): {her[m].sum():.1f}->{code[m].sum():.1f} bits, gate {g[m].mean():.2f}")
            print(f"{tag}: " + ("\n".join(parts) if VERBOSE else "; ".join(parts)), flush=True)

    read("init")
    if fit:
        opt = torch.optim.Adam(model.parameters(), lr=0.02)
        t0 = time.time()
        gen = torch.Generator().manual_seed(7)
        for step in range(1, steps + 1):
            opt.zero_grad()
            loss = 0.0
            for name, (b, _) in regions.items():
                idx = torch.randperm(b.N, generator=gen)[:4096]
                code, her, g, _ = joined(model, b, idx)
                loss = loss + (code - her).mean()
            loss = loss + wdec * (model.W ** 2).sum() + tdec * sum((t ** 2).sum() for t in model.tables)
            loss.backward()
            if GATE_ONLY:
                for prm in model.parameters():
                    if prm is not model.W and prm is not model.c:
                        prm.grad = None
                keep = torch.zeros_like(model.c)
                keep[GATE] = 1.0
                model.W.grad.mul_(keep[:, None])
                model.c.grad.mul_(keep)
            opt.step()
            if step % 25 == 0:
                read(f"step {step} ({time.time() - t0:.0f} s)")
                torch.save(model.state_dict(), out)
    torch.save(model.state_dict(), out)


if __name__ == "__main__":
    main()
