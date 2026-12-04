#!/usr/bin/env python3
"""The check read at a figure's open (a ruler, floats): at a record's answer place, each digit hypothesis a is weighed by the sum over
the figure's completions w (digits below its radix, lengths 0..D, each length alike) of the closure on all four rings at once,
L(a) = log2 sum_l rho_l b^-l sum_{|w|=l} prod_q q <P_{aw}, Q_q>, in place of the closure read as if a closed the figure. Everything else
is r1_join's read. usage: r1_ahead.py STATE.pt [--fit STEPS OUT.pt] REGION=CODEC:TABLE:RING_PARTS:KIND_PARTS ..."""
import sys, time, math
import numpy as np
import torch
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from r1_fit import RINGS, UNITS, STRIDE_AT, GATE, LN2, Ring  # noqa
import r1_join as J  # noqa
torch.set_default_dtype(torch.float64)
DIG = list(range(20, 30))
DEPTH = {10: 3, 2: 7}


def radix_of(h, f):
    """The figure's stride on ring 13 (2 and 10 are themselves there), from its stride head."""
    ri = RINGS.index(13)
    beta = h[f][:, STRIDE_AT[ri]:STRIDE_AT[ri] + len(UNITS[ri])]
    return torch.tensor(UNITS[ri])[beta.argmax(1)]


def ahead_L(model, b, h, pref, Qs, idx, rho_logit=None):
    """L(a) for the digit candidates at the places idx (answers), [n, 10]."""
    f, k = b.cf[idx], b.ck[idx]
    rad = radix_of(h, f)
    out = torch.zeros(len(idx), len(DIG))
    for radix in (2, 10):
        sel = (rad == radix).nonzero().squeeze(1)
        if len(sel) == 0:
            continue
        D = DEPTH[radix]
        cs = DIG[:radix]
        fs, ks = f[sel], k[sel]
        Pa, U = [], []  # per ring: candidates' densities [m, 10, q]; completions' backward vectors per length [m, n_w, q]
        for ri, q in enumerate(RINGS):
            beta = Ring.soft2(h[fs][:, STRIDE_AT[ri]:STRIDE_AT[ri] + len(UNITS[ri])])  # [m, nb]
            K = Ring.soft2(model.kern[:, model.kat[ri]:model.kat[ri] + q])  # [A, q]
            Pb = pref[ri][fs, ks]
            M = (Pb[:, model.inv[ri]] * beta[:, :, None]).sum(1)  # [m, q]
            Kd = K[DIG][:, model.circ[ri]]  # [10, q(r), q(u)]
            Pa.append(torch.einsum("mu,dru->mdr", M, Kd))
            # backward: (M_c^T v)(s) = sum_b beta_b (K_c^T v)(b s), (K_c^T v)(u) = sum_r v(r) K_c(r - u)
            Kc = K[cs][:, model.circ[ri]]  # [C, r, u]
            bs = torch.tensor([[(bb * s) % q for s in range(q)] for bb in UNITS[ri]])  # [nb, q]
            v = q * Qs[ri][fs]  # [m, q]
            lev = [v[:, None, :]]
            for l in range(D):
                prev = lev[-1]  # [m, W, q]
                KT = torch.einsum("mwr,cru->mcwu", prev, Kc)  # [m, C, W, q(u)]
                nxt = (KT[..., bs] * beta[:, None, None, :, None]).sum(3)  # [m, C, W, q(s)]
                lev.append(nxt.reshape(nxt.shape[0], -1, q))
            U.append(lev)
        rho = torch.full((D + 1,), 1.0 / (D + 1)) if rho_logit is None else torch.softmax(rho_logit[:D + 1], 0)
        tot = torch.zeros(len(sel), len(DIG))
        for l in range(D + 1):
            prod = None
            for ri in range(len(RINGS)):
                val = torch.einsum("mdq,mwq->mdw", Pa[ri], U[ri][l])
                prod = val if prod is None else prod * val
            tot = tot + rho[l] * prod.mean(2)
        out[sel] = torch.log2(tot.clamp(min=1e-300))
    return out


def joined_ahead(model, b, idx=None, ahead=True, rho_logit=None):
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
    if idx is None:
        idx = torch.arange(b.N)
    f, k, opens, x = b.cf[idx], b.ck[idx], b.copens[idx], b.cx[idx]
    gl = (b.cread[idx] @ model.W.T + model.c)[:, GATE]
    Lnon, Lclose = 0.0, 0.0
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
    if ahead:
        tags = b.tags[idx.numpy()]
        ans = torch.tensor(np.isin(tags, ["answer: earlier", "answer: last"])).nonzero().squeeze(1)
        if len(ans):
            La = ahead_L(model, b, h, pref, Qs, idx[ans], rho_logit)
            Lsub = L[ans]
            Lsub[:, DIG] = La
            L[ans] = Lsub
    L[:, J.GROUND] = Lclose
    L[:, J.MARK] = Lclose
    lg = torch.nn.functional.logsigmoid(gl * LN2)[:, None]
    l1g = torch.nn.functional.logsigmoid(-gl * LN2)[:, None]
    z = torch.logaddexp(l1g + torch.zeros_like(L), lg + L * LN2) / LN2
    logits = b.clogp[idx] + z
    code = -(logits.gather(1, x[:, None]).squeeze(1) - torch.logsumexp(logits * LN2, 1) / LN2)
    her = -b.clogp[idx].gather(1, x[:, None]).squeeze(1)
    return code, her, torch.sigmoid(gl * LN2)


def report(model, regions, tag):
    with torch.no_grad():
        for name, hv in regions.items():
            for half, b in zip(("fit", "held"), hv):
                rows = []
                for ahead in (False, True):
                    code, her, g = joined_ahead(model, b, ahead=ahead)
                    rows.append((code, her))
                for tg in ("answer: earlier", "answer: last", "answer: close", "other"):
                    m = torch.tensor(b.tags == tg)
                    if m.sum():
                        print(f"{tag} {name}/{half} {tg} ({int(m.sum())}): her {rows[0][1][m].sum():.1f} -> close {rows[0][0][m].sum():.1f} -> ahead {rows[1][0][m].sum():.1f} bits", flush=True)


def main():
    args = sys.argv[1:]
    model = Ring(1)
    model.load_state_dict(torch.load(args[0]))
    regions = {}
    for spec in args[1:]:
        name, rest = spec.split("=", 1)
        codec, table, rp, kinds = rest.split(":")
        rows, bad = J.rows_of(table, rp, kinds.split(","), J.codec_inverse(codec))
        regions[name] = [J.Built([r for i, r in enumerate(rows) if i % 2 == hh]) for hh in (0, 1)]
        print(f"{name}: {len(rows)} rows ({bad} refused)", flush=True)
    t0 = time.time()
    report(model, regions, "founded")
    print(f"read in {time.time() - t0:.0f} s")


if __name__ == "__main__":
    main()
