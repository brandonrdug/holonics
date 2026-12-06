#!/usr/bin/env python3
"""A deep contact whose sites are rare by design (record of December 6, section 4c). No inputs; a few minutes.

Forty parent contexts with laws q_P (Dirichlet 1/2 over 16 residues); 20,000 child contexts, each near its parent
(q_c ~ Dirichlet(20 q_P)), drawn at Zipf rates (exponent 1) by 20,000 places a lap. The face is theta_P log q_P + theta_c l_c
with theta_P = 0.4, theta_c = 0.6 and the parent's term grown, and again with theta_P = 0, theta_c = 1 (the deep term carries the
place alone); without the deep contact it is log q_P. A place's saving is
log2 face(x) - log2 q_P(x) at the drawn x, read before the deposit (counts are deposited in batches of 200 places; the store
halves at 256). The child's term l_c opens one of two ways:
  uniform:   l_c = log((8n + 1)/(8W + K))            (the lead's estimator)
  at parent: l_c = log((n + G q_P)/(W + G))           (the family's barycentre with mass G; G = 20 is the true spread, 5 and 80
                                                       are misreadings)
A trial is the contact from no counts at lap 1. Its lap saving S_k at age k is fitted as S_inf - D/k over laps 2..L, and the fit's
prediction for laps 61-120 is set against what the same contact saved there. The share of places whose site holds 128 or more
(the maturity mask) is read too. Floats are the ruler's."""
import numpy as np

K, NP, NC, PLACES, LAPS, BATCH, CAP = 16, 40, 20000, 20000, 120, 200, 256
THP, THC = 0.4, 0.6


def world(seed):
    rng = np.random.default_rng(seed)
    qP = rng.dirichlet(np.ones(K) * 0.5, size=NP)
    par = np.arange(NC) % NP
    qC = np.array([rng.dirichlet(20 * qP[par[i]] + 1e-9) for i in range(NC)])
    qC = np.maximum(qC, 1e-12); qC /= qC.sum(axis=1, keepdims=True)
    rate = 1 / (rng.permutation(NC) + 1.0); rate /= rate.sum()
    ctx = rng.choice(NC, size=(LAPS, PLACES), p=rate)
    u = rng.random((LAPS, PLACES))
    return qP, par, qC, ctx, u


def run(w, mode, G=20.0, THP=0.4, THC=0.6):
    qP, par, qC, ctx, u = w
    c = np.zeros((NC, K)); W = np.zeros(NC)
    S = np.zeros(LAPS); Sm = np.zeros(LAPS); share = np.zeros(LAPS)
    for k in range(LAPS):
        for b in range(0, PLACES, BATCH):
            i = ctx[k, b:b + BATCH]; pp = qP[par[i]]
            x = (qC[i].cumsum(axis=1) < u[k, b:b + BATCH, None]).sum(axis=1).clip(max=K - 1)
            if mode == "uniform":
                l = np.log((8 * c[i] + 1) / (8 * W[i, None] + K))
            else:
                l = np.log((c[i] + G * pp) / (W[i, None] + G))
            z = THP * np.log(pp) + THC * l
            z -= z.max(axis=1, keepdims=True)
            lf = z - np.log(np.exp(z).sum(axis=1, keepdims=True))
            r = np.arange(len(i))
            s = (lf[r, x] - np.log(pp[r, x])) / np.log(2)
            grown = W[i] >= 128
            S[k] += s.sum(); Sm[k] += s[grown].sum(); share[k] += grown.sum()
            np.add.at(c, (i, x), 1); np.add.at(W, i, 1)
            full = W >= CAP
            if full.any():
                c[full] /= 2; W[full] /= 2
    return S, Sm, share / PLACES


def fit(S, L):
    k = np.arange(2, L + 1); X = np.c_[np.ones(len(k)), -1 / k]
    a, d = np.linalg.lstsq(X, S[1:L], rcond=None)[0]
    return a, d


if __name__ == "__main__":
    out = [f"Deep contact: {NC} child sites over {NP} parents, K {K}, {PLACES} places a lap, {LAPS} laps; saving in bits a lap"]
    late = np.arange(61, LAPS + 1)
    ARMS = ((0.4, 0.6, "uniform", None), (0.4, 0.6, "parent", 20.0), (0.4, 0.6, "parent", 5.0), (0.4, 0.6, "parent", 80.0),
            (0.0, 1.0, "uniform", None), (0.0, 1.0, "parent", 20.0), (0.0, 1.0, "parent", 5.0))
    for seed in (1, 2, 3):
        w = world(seed)
        out.append(f"  seed {seed}")
        for thp, thc, mode, G in ARMS:
            S, Sm, share = run(w, mode, G if G else 20.0, thp, thc)
            name = (f"th {thc:g}, " + ("uniform opening" if mode == "uniform" else f"at parent, G {G:g}"))
            lr = S[60:].mean(); sd = S[60:].std()
            out.append(f"    {name:24s} lap 1 {S[0]:8.0f}  2 {S[1]:7.0f}  5 {S[4]:7.0f}  20 {S[19]:7.0f}  laps 61-120 {lr:7.0f}"
                       f" (sd {sd:4.0f});  debt over laps 1-20 {np.sum(lr - S[:20]):8.0f}")
            out.append(f"    {'':24s} masked share of places {share[0]:.3f} lap 1, {share[60:].mean():.3f} late;"
                       f" masked saving late {Sm[60:].mean():7.0f}")
            preds = []
            for L in (4, 8, 16):
                a, d = fit(S, L)
                pred = a - d * np.mean(1 / late)
                preds.append(f"L {L:2d}: S_inf {a:7.0f} D {d:7.0f} predicts {pred:7.0f}")
            out.append(f"    {'':24s} fit S_k = S_inf - D/k on laps 2..L, " + ";  ".join(preds))
    print("\n".join(out))
    open(__file__.replace("rare.py", "rare_output.txt"), "w").write("\n".join(out) + "\n")
