#!/usr/bin/env python3
"""What a record's own stride buys the ring on the rules region (a ruler, floats): rows_r1e's join on the held half of the rules train
table, with each ring's stride read from the record's closed prompt lines (radix_menu.py's closure) in place of the stride heads.

usage: radix_join.py STATE.pt CODEC TABLE RING_PARTS KIND_PARTS[,..]
"""
import math, re, sys
import numpy as np
import torch
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from r1_fit import RINGS, UNITS, STRIDE_AT, GATE, LN2, Ring  # noqa: E402
import r1_join as J  # noqa: E402

pat = re.compile(r'^(\d+) ([*+]) (\d+) = (\d+)$')


def vmod(s, b, q):
    v = 0
    for ch in s:
        v = (v * b + int(ch)) % q
    return v


def located(prompt):
    """Per ring, the strides in Z/q every closed prompt line closes under."""
    lines = [pat.match(l).groups() for l in prompt.split("\n") if pat.match(l)]
    out = []
    for q in RINGS:
        alive = set(range(q))
        for x, op, y, z in lines:
            alive = {b for b in alive if vmod(z, b, q) == ((vmod(x, b, q) * vmod(y, b, q)) if op == "*" else (vmod(x, b, q) + vmod(y, b, q))) % q}
        out.append(alive)
    return out


def joined(model, b, beta_over, drop, gate_over=None):
    h = model.heads(b.read)
    pref = []
    betas = []
    for ri, q in enumerate(RINGS):
        beta = Ring.soft2(h[:, STRIDE_AT[ri]:STRIDE_AT[ri] + len(UNITS[ri])])
        if beta_over is not None:
            beta = torch.where(beta_over[ri].sum(1, keepdim=True) > 0, beta_over[ri], beta)
        betas.append(beta)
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
    idx = torch.arange(b.N)
    f, k, opens, x = b.cf, b.ck, b.copens, b.cx
    hc = b.cread @ model.W.T + model.c
    gl = hc[:, GATE] if gate_over is None else gate_over(b.cread)
    Lnon = 0.0; Lclose = 0.0
    for ri, q in enumerate(RINGS):
        Pb = pref[ri][f, k]
        M = (Pb[:, model.inv[ri]] * betas[ri][f][:, :, None]).sum(1)
        Q = Qs[ri][f]
        shift = torch.tensor([[(u + d) % q for u in range(q)] for d in range(q)])
        C = torch.einsum("nu,ndu->nd", M, Q[:, shift])
        K = Ring.soft2(model.kern[:, model.kat[ri]:model.kat[ri] + q])
        ln = torch.log2((q * C @ K.T).clamp(min=1e-300))
        lc = torch.log2((q * (Pb * Q).sum(1)).clamp(min=1e-300))
        if drop is not None:
            keep = (~drop[ri][f]).double()
            ln = ln * keep[:, None]; lc = lc * keep
        Lnon = Lnon + ln; Lclose = Lclose + lc
    Lclose = torch.where(opens, torch.zeros_like(Lclose), Lclose)
    L = Lnon.clone(); L[:, J.GROUND] = Lclose; L[:, J.MARK] = Lclose
    lg = torch.nn.functional.logsigmoid(gl * LN2)[:, None]
    l1g = torch.nn.functional.logsigmoid(-gl * LN2)[:, None]
    z = torch.logaddexp(l1g + torch.zeros_like(L), lg + L * LN2) / LN2
    logits = b.clogp + z
    code = -(logits.gather(1, x[:, None]).squeeze(1) - torch.logsumexp(logits * LN2, 1) / LN2)
    her = -b.clogp.gather(1, x[:, None]).squeeze(1)
    return code, her, torch.sigmoid(gl * LN2), L.gather(1, x[:, None]).squeeze(1)


def main():
    torch.set_num_threads(4)
    state, codec, table, rp, kinds = sys.argv[1:6]
    rows, bad = J.rows_of(table, rp, kinds.split(","), J.codec_inverse(codec))
    prompts = {}
    for line in open(table, encoding="latin1"):
        w = line.rstrip("\n").split("\t")
        prompts[w[0]] = J.unescape(w[1])
    model = Ring(1)
    model.load_state_dict(torch.load(state))
    for prm in model.parameters():
        prm.requires_grad_(False)
    out = {}
    for half in (0, 1):
        rs = [r for i, r in enumerate(rows) if i % 2 == half]
        counts = [J.Built([r]).F for r in rs]
        b = J.Built(rs)
        assert sum(counts) == b.F, (sum(counts), b.F)
        rowof = np.repeat(np.arange(len(rs)), counts)
        loc = [located(prompts[r[0]]) for r in rs]
        over, drop = [], []
        stats = [0, 0, 0]
        for ri, q in enumerate(RINGS):
            us = UNITS[ri]
            o = torch.zeros(b.F, len(us)); d = torch.zeros(b.F, dtype=torch.bool)
            for fi in range(b.F):
                al = loc[rowof[fi]][ri]
                au = [us.index(v) for v in al if v in us]
                if len(al) == 1 and au:
                    o[fi, au[0]] = 1.0
                elif au and all(v in us for v in al):
                    o[fi, au] = 1.0 / len(au)
                else:
                    d[fi] = True
            over.append(o); drop.append(d)
        tags = b.tags
        out[half] = (b, over, drop, tags)
    for name, (bo, do) in (("as founded", (False, False)), ("record's stride", (True, True))):
        b, over, drop, tags = out[1]
        with torch.no_grad():
            code, her, g, L = joined(model, b, over if bo else None, drop if do else None)
        parts = [f"{name}: rules held {her.sum():.1f}->{code.sum():.1f} bits (gate {g.mean():.2f})"]
        for tg in ("answer: earlier", "answer: last", "answer: close", "other"):
            m = torch.tensor(tags == tg)
            if m.sum() > 0:
                parts.append(f"    {tg} ({int(m.sum())}): {her[m].sum():.1f}->{code[m].sum():.1f} bits, gate {g[m].mean():.2f}, closure at the written symbol {L[m].mean():.2f} bits")
        print("\n".join(parts), flush=True)
    # the gate located again on the fitted half with the record's stride
    bf, overf, dropf, _ = out[0]
    gw = torch.nn.Parameter(model.W[GATE].detach().clone()); gc = torch.nn.Parameter(model.c[GATE].detach().clone())
    opt = torch.optim.Adam([gw, gc], lr=0.05)
    for step in range(150):
        opt.zero_grad()
        code, her, g, L = joined(model, bf, overf, dropf, gate_over=lambda r: r @ gw + gc)
        loss = (code - her).mean() + 1e-2 * (gw ** 2).sum()
        loss.backward(); opt.step()
    b, over, drop, tags = out[1]
    with torch.no_grad():
        code, her, g, L = joined(model, b, over, drop, gate_over=lambda r: r @ gw + gc)
    parts = [f"record's stride, gate located on rules: rules held {her.sum():.1f}->{code.sum():.1f} bits (gate {g.mean():.2f})"]
    for tg in ("answer: earlier", "answer: last", "answer: close", "other"):
        m = torch.tensor(tags == tg)
        if m.sum() > 0:
            parts.append(f"    {tg} ({int(m.sum())}): {her[m].sum():.1f}->{code[m].sum():.1f} bits, gate {g[m].mean():.2f}")
    print("\n".join(parts), flush=True)


if __name__ == "__main__":
    main()
