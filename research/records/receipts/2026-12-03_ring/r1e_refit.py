#!/usr/bin/env python3
"""rows_r1e's founding: R1d's (r1d_sharp.py) with the stride heads freed beside the gate and the sharpness, on every kind the diet draws
(worked, binary, prose, shown, code, rules), a ruler's fit in floats. With CONTINUE=1 it starts from R1d's founding.

usage: r1e_refit.py INIT.pt OUT.pt REGION=... ...   (the regions as r1_join.py takes them)

The stride rows move under a pull back to where they start (1e-2 times their squared travel), as the gate's slopes do toward zero.
r1e_refit_gate.out is the same fit with the stride heads held (r1d_sharp.py over the six kinds); r1e_refit.out is this one.
"""
import sys
import time

import torch

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from r1_fit import RINGS, GATE, Ring, SLOTS, STRIDE_AT, UNITS  # noqa: E402
import r1_join as J  # noqa: E402

DIG = list(range(20, 30))


def main():
    torch.set_num_threads(4)
    init, out = sys.argv[1], sys.argv[2]
    regions = {}
    for spec in sys.argv[3:]:
        name, rest = spec.split("=", 1)
        codec, table, rp, kinds = rest.split(":")
        rows, bad = J.rows_of(table, rp, kinds.split(","), J.codec_inverse(codec))
        regions[name] = [J.Built([r for i, r in enumerate(rows) if i % 2 == h]) for h in (0, 1)]
    model = Ring(1)
    model.load_state_dict(torch.load(init))
    base = model.kern.detach().clone()
    onehot = torch.zeros_like(base)
    for ri, q in enumerate(RINGS):
        sl = slice(model.kat[ri], model.kat[ri] + q)
        for c in DIG:
            onehot[c, sl] = (base[c, sl] == base[c, sl].max()).double()
    import os
    cont = bool(os.environ.get("CONTINUE"))
    s0 = [float(base[DIG, model.kat[ri]:model.kat[ri] + q].max(1).values.mean()) for ri, q in enumerate(RINGS)] if cont else [4.0] * len(RINGS)
    sharp = torch.nn.Parameter(torch.tensor(s0))
    tmask = [(t.detach() == t.detach().max()).double() * (t.detach().max() > 0) for t in model.tables]
    tmask = [torch.where(m.sum(-1, keepdim=True) > 0, m, torch.zeros_like(m)) for m in tmask]
    st0 = [float(t.detach().max()) for t in model.tables]
    sharp_t = torch.nn.Parameter(torch.tensor(st0))
    gw = torch.nn.Parameter(model.W.detach()[GATE].clone() if cont else torch.zeros(model.W.shape[1]))
    gc = torch.nn.Parameter(model.c.detach()[GATE].clone() if cont else torch.tensor(-6.0))
    NS = STRIDE_AT[-1] + len(UNITS[-1])
    sw = torch.nn.Parameter(model.W.detach()[:NS].clone())
    sc = torch.nn.Parameter(model.c.detach()[:NS].clone())
    sw0 = sw.detach().clone()
    steps, lr = int(os.environ.get("STEPS", "150")), float(os.environ.get("LR", "0.02"))
    W0, c0 = model.W.detach().clone(), model.c.detach().clone()
    del model.kern, model.W, model.c, model.tables
    ringmask = torch.zeros(len(RINGS), base.shape[1])
    for ri, q in enumerate(RINGS):
        ringmask[ri, model.kat[ri]:model.kat[ri] + q] = 1.0

    def set_params():
        k = base.clone()
        k[DIG] = onehot[DIG] * (sharp @ ringmask)[None, :]
        model.kern = k
        W = W0.clone()
        W[GATE] = gw
        W[:NS] = sw
        model.W = W
        c = c0.clone()
        c[GATE] = gc
        c[:NS] = sc
        model.c = c
        model.tables = [tmask[ri] * sharp_t[ri] for ri in range(len(RINGS))]

    def read(tag):
        with torch.no_grad():
            set_params()
            parts = [f"{tag}: sharpness {[round(float(v), 2) for v in sharp]}, tables {[round(float(v), 2) for v in sharp_t]}"]
            for name, (fb, hb) in regions.items():
                code, her, g, _ = J.joined(model, hb)
                parts.append(f"  {name} held {her.sum():.1f}->{code.sum():.1f} bits (gate {g.mean():.2f})")
                for tg in ("answer: earlier", "answer: last", "answer: close", "other"):
                    m = torch.tensor(hb.tags == tg)
                    if m.sum() > 0:
                        parts.append(f"    {tg} ({int(m.sum())}): {her[m].sum():.1f}->{code[m].sum():.1f} bits, gate {g[m].mean():.2f}")
            print("\n".join(parts), flush=True)

    read("init")
    opt = torch.optim.Adam([sharp, sharp_t, gw, gc, sw, sc], lr=lr)
    gen = torch.Generator().manual_seed(7)
    t0 = time.time()
    for step in range(1, steps + 1):
        opt.zero_grad()
        set_params()
        loss = 1e-2 * (gw ** 2).sum() + 1e-2 * ((sw - sw0) ** 2).sum()
        for name, (fb, _) in regions.items():
            idx = torch.randperm(fb.N, generator=gen)[:4096]
            code, her, g, _ = J.joined(model, fb, idx)
            loss = loss + (code - her).mean()
        loss.backward()
        opt.step()
        if step % 50 == 0:
            read(f"step {step} ({time.time() - t0:.0f} s)")
            with torch.no_grad():
                full = torch.load(init)
                full.update({"kern": model.kern.detach().clone(), "W": model.W.detach().clone(), "c": model.c.detach().clone()})
                full.update({f"tables.{ri}": model.tables[ri].detach().clone() for ri in range(len(RINGS))})
                torch.save(full, out.replace(".pt", f".s{step}.pt"))
    with torch.no_grad():
        set_params()
        sd = {"kern": model.kern, "W": model.W, "c": model.c}
        sd.update({f"tables.{ri}": model.tables[ri] for ri in range(len(RINGS))})
        full = torch.load(init)
        full.update({k: v.detach().clone() for k, v in sd.items()})
        torch.save(full, out)


if __name__ == "__main__":
    main()
