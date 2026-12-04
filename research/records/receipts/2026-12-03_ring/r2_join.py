#!/usr/bin/env python3
"""R2's join, the check one place ahead, on the host (a ruler, floats; the founding of R2's heads). With weight g0 the figure is a record's answer that closes at
a, with g1 one that closes one place after a, the next symbol c alike over the symbols the menu located (PT=face draws it from her face at
this place instead; a symbol whose kernel the ring has not located steps nothing and closes at the ratio one):
   z(a) = log2(1 - g0 - g1 + g0 2^L0(a) + g1 sum_c p~(c) 2^L(ac)),   L(ac) = sum_q log2 q <P_ac, Q_q>   (all four rings at once)
g0, g1 a softmax over (open, closes at a, closes after a) from two heads over her read. usage:
  r2_join.py STATE.pt OUT.pt STEPS REGION=... ...   (STEPS 0: read only; the regions as r1_join takes them)"""
import sys, time, os
import numpy as np
import torch
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from r1_fit import RINGS, UNITS, STRIDE_AT, GATE, LN2, Ring  # noqa
import r1_join as J  # noqa
torch.set_default_dtype(torch.float64)
DIG = torch.tensor(list(range(20, 30)))


def joined2(model, b, idx, w1, c1, split=True):
    h = model.heads(b.read)
    pref = []
    for ri, q in enumerate(RINGS):
        beta = Ring.soft2(h[:, STRIDE_AT[ri]:STRIDE_AT[ri] + len(UNITS[ri])])
        K = Ring.soft2(model.kern[:, model.kat[ri]:model.kat[ri] + q])
        P = torch.zeros(b.F, q); P[:, 0] = 1.0
        hist = [P]
        for t in range(b.lmax):
            act = b.active[t]
            M = (P[act][:, model.inv[ri]] * beta[act][:, :, None]).sum(1)
            Kc = K[b.cls[act, t]][:, model.circ[ri]]
            P = P.index_put((act,), torch.einsum("nu,nru->nr", M, Kc))
            hist.append(P)
        pref.append(torch.stack(hist, 1))
    closed = [pref[ri][torch.arange(b.F), J._lens(b)] for ri in range(len(RINGS))]
    Qs, _, _ = model.predicted(J._RegionView(b, closed), h, closed, torch.arange(b.F))
    f, k, opens, x = b.cf[idx], b.ck[idx], b.copens[idx], b.cx[idx]
    hc = b.cread[idx] @ model.W.T + model.c
    g0l = hc[:, GATE]
    Lnon, Lclose, L1 = 0.0, 0.0, 0.0
    pf = torch.softmax(b.clogp[idx] * LN2, 1)  # her face, [n, A]
    if os.environ.get("PT", "uniform") == "face":
        pd = pf[:, DIG]
        pd = pd / pf[:, [c for c in range(pf.shape[1]) if c not in (J.GROUND, J.MARK)]].sum(1, keepdim=True)  # the digits' share
    else:
        pd = torch.full((len(idx), len(DIG)), 1.0 / len(DIG))  # the symbols whose kernels the ring has located, alike
    rest = 1.0 - pd.sum(1, keepdim=True)
    Lac = 0.0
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
        if split:
            Pa = torch.einsum("nu,aru->nar", M, K[DIG][:, model.circ[ri]])  # each digit candidate's density after it, [n, 10, q]
            # (a symbol whose kernel the founding left flat leaves the density flat, so its closure ahead is the ratio one)
            Ma = (Pa[:, :, model.inv[ri]] * beta[:, None, :, None]).sum(2)  # stepped by the stride, [n, A, q]
            Kd = K[DIG][:, model.circ[ri]]  # [10, r, u]
            Pac = torch.einsum("nau,dru->nadr", Ma, Kd)  # [n, A, 10, q]
            Lac = Lac + torch.log2((q * torch.einsum("nadr,nr->nad", Pac, Q)).clamp(min=1e-300))
    Lclose = torch.where(opens, torch.zeros_like(Lclose), Lclose)
    L0 = Lnon.clone()
    L0[:, J.GROUND] = Lclose
    L0[:, J.MARK] = Lclose
    if split:
        g1l = b.cread[idx] @ w1 + c1
        lg = torch.log_softmax(torch.stack([torch.zeros_like(g0l), g0l, g1l], 1) * LN2, 1) / LN2  # log2 of (open, g0, g1)
        r1 = torch.zeros_like(L0)
        r1[:, DIG] = torch.log2((torch.einsum("nd,nad->na", pd, torch.exp2(Lac)) + rest).clamp(min=1e-300))
        z = torch.logsumexp(torch.stack([lg[:, 0:1] + 0 * L0, lg[:, 1:2] + L0, lg[:, 2:3] + r1], 0) * LN2, 0) / LN2
        g1 = torch.exp2(lg[:, 2])
    else:
        lg = torch.nn.functional.logsigmoid(g0l * LN2)[:, None]
        l1g = torch.nn.functional.logsigmoid(-g0l * LN2)[:, None]
        z = torch.logaddexp(l1g + torch.zeros_like(L0), lg + L0 * LN2) / LN2
        g1 = torch.zeros_like(g0l)
    logits = b.clogp[idx] + z
    code = -(logits.gather(1, x[:, None]).squeeze(1) - torch.logsumexp(logits * LN2, 1) / LN2)
    her = -b.clogp[idx].gather(1, x[:, None]).squeeze(1)
    return code, her, torch.sigmoid(g0l * LN2), g1


def main():
    init, out, steps = sys.argv[1], sys.argv[2], int(sys.argv[3])
    regions = {}
    for spec in sys.argv[4:]:
        name, rest = spec.split("=", 1)
        codec, table, rp, kinds = rest.split(":")
        rows, bad = J.rows_of(table, rp, kinds.split(","), J.codec_inverse(codec))
        regions[name] = [J.Built([r for i, r in enumerate(rows) if i % 2 == hh]) for hh in (0, 1)]
    model = Ring(1)
    sd = torch.load(init)
    model.load_state_dict({k: v for k, v in sd.items() if k in model.state_dict()})
    D = model.W.shape[1]
    w1 = torch.nn.Parameter(sd.get("w1", torch.zeros(D)).clone())
    c1 = torch.nn.Parameter(sd.get("c1", torch.tensor(-6.0)).clone())
    gw = torch.nn.Parameter(model.W.detach()[GATE].clone())
    gc = torch.nn.Parameter(model.c.detach()[GATE].clone())
    W0, c0 = model.W.detach().clone(), model.c.detach().clone()
    del model.W, model.c

    def setp():
        W = W0.clone(); W[GATE] = gw; model.W = W
        c = c0.clone(); c[GATE] = gc; model.c = c

    def read(tag):
        with torch.no_grad():
            setp()
            for name, (fb, hb) in regions.items():
                for split in (False, True):
                    parts = [joined2(model, hb, ch, w1, c1, split) for ch in torch.arange(hb.N).split(4096)]
                    code, her, g0, g1 = (torch.cat([p[i] for p in parts]) for i in range(4))
                    s = f"{tag} {name} held {'split' if split else 'close'}: {her.sum():.1f}->{code.sum():.1f}"
                    for tg in ("answer: earlier", "answer: last", "answer: close", "other"):
                        m = torch.tensor(hb.tags == tg)
                        if m.sum():
                            s += f" | {tg.split(': ')[-1]} {her[m].sum():.1f}->{code[m].sum():.1f} (g0 {g0[m].mean():.2f} g1 {g1[m].mean():.2f})"
                    print(s, flush=True)

    read("init")
    if steps:
        opt = torch.optim.Adam([gw, gc, w1, c1], lr=float(os.environ.get("LR", "0.05")))
        gen = torch.Generator().manual_seed(7)
        t0 = time.time()
        for step in range(1, steps + 1):
            opt.zero_grad(); setp()
            loss = 1e-2 * ((gw ** 2).sum() + (w1 ** 2).sum())
            for name, (fb, _) in regions.items():
                idx = torch.randperm(fb.N, generator=gen)[:2048]
                code, her, _, _ = joined2(model, fb, idx, w1, c1, True)
                loss = loss + (code - her).mean()
            loss.backward(); opt.step()
            if step % 50 == 0:
                read(f"step {step} ({time.time() - t0:.0f} s)")
                full = dict(sd); full.update({"W": model.W.detach().clone(), "c": model.c.detach().clone(), "w1": w1.detach().clone(), "c1": c1.detach().clone()})
                torch.save(full, out.replace(".pt", f".s{step}.pt"))


if __name__ == "__main__":
    main()
