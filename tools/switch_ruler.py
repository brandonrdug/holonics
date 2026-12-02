#!/usr/bin/env -S python3 -I
"""A ruler on the host: the series meet's switch read from her state, fitted by the joint comparison.

Usage: python3 tools/switch_ruler.py PARTS [PARTS ...] [plant] [held=WORD] [keys=read,question,weighed]
       python3 tools/switch_ruler.py PARTS [PARTS ...] keys=question fitall found=OUT [eval=PARTS,PARTS]
       python3 tools/switch_ruler.py PARTS [PARTS ...] apply=FIT

PARTS is `athena host complete-language read-switch-parts`'s output (per reference place: the row's label, the place, the written
symbol, her read, the question's mean read, her own face's codes on 2^-20 bits, the fovea's own face's numerators over 2^16 A). The
switched series meet codes the written symbol x with m(u) ∝ p(u) f'(u), f' = (1 − ρ) u + ρ f (u the uniform face): the fovea's evidence
added to hers where it applies, with ρ = σ(⟨a, r̂⟩ + ⟨a', q̄⟩ + b) read from her read and the question's mean read (each coordinate
centred and scaled on the fit half). The fit is the joint code's own descent (its covector at ρ's logit is π − r, the formal thread's M6a),
by full-batch Adam on the fit half (each kind's rows alternate, the first fit), and the read half is read: by row kind and over each
file, the code a row of her face alone (ρ = 0), of the series (ρ = 1) and of the switched series. With `plant`, a coordinate is set to
+1 on the rows of kinds whose series code is under her face's on the fit half and -1 elsewhere, and the fit must find the switch (rule
11). With `held=WORD`, the kinds whose name holds WORD stay out of the fit and are read whole (every row), as her mix holds the lowercase
letters out of every move: whether a switch fitted where she moves reaches a set she never moved. With `keys=`, the switch reads only the
named parts: `read` her read at the place, `question` the question's mean read, `weighed` the question's reads weighed by her own face's
share of each written symbol (the formal thread's G10: the template, which every set's rows share, weighs most). With `fitall`, every row
of the given files is fitted (the line's own rows, `write-cross-rows`), `found=OUT` writes the switch in the engine's units (its slopes
over the question's mean read on 2^-24, its log-odds in bits on 2^-16: `found-fovea … switched OUT`), and `eval=` reads other files whole
with that switch. With `apply=FIT`, a switch in the engine's units (a `found=` file) is applied unchanged to every row of the given files
(the formal thread's G12: a switch founded on one state read on another's questions). A ruler: nothing is trained in the machine.

Why (the formal thread's G9, December 2 06:20 UTC; the record HER_FACETS… §6.13): fitted by the fovea's own code, the switch stood
open on every kind of the cross panel (0.94 to 0.999) and the series cost close-capitals 5 bits a row; one switch a kind fitted on the
joint code read the whole cross panel at 3.07 bits a row. Whether a switch read from her state reaches that ceiling is the premise of
founding it as a kind of its own.
"""
import sys

import numpy as np


def load(path):
    out = []
    seen = {}
    for line in open(path):
        w = line.rstrip("\n").split("\t")
        label, place, x = w[0], int(w[1]), int(w[2])
        kind = ":".join(label.split(":")[:2])
        r = np.array(w[3].split(), dtype=float) / 65536.0
        q = np.array(w[4].split(), dtype=float) / 65536.0
        cp = np.array(w[5].split(), dtype=float) / 2.0**20
        fnum = np.array(w[6].split(), dtype=float)
        qw = np.array(w[7].split(), dtype=float) / 65536.0 if len(w) > 7 else q
        out.append((label, kind, place, x, r, q, cp, fnum, qw))
    # rows in order; a kind's rows alternate fit, read
    rows = []
    for item in out:
        if not rows or rows[-1][0] != item[0]:
            rows.append((item[0], item[1], []))
        rows[-1][2].append(item)
    fit_rows = set()
    for label, kind, _ in rows:
        seen[kind] = seen.get(kind, 0) + 1
        if seen[kind] % 2 == 1:
            fit_rows.add(label)
    return out, fit_rows


KEYS = ["read", "question"]


def arrays(places):
    a = len(places[0][7])
    x = np.array([p[3] for p in places])
    pick = {"read": 4, "question": 5, "weighed": 8}
    feats = np.array([np.concatenate([p[pick[k]] for k in KEYS]) for p in places])
    logp = -np.array([p[6] for p in places])  # log2 p
    f = np.array([p[7] for p in places]) / (65536.0 * a)
    return x, feats, logp, f, a


def codes(rho, x, logp, f, a):
    """−log2 m(x) for each place under the switched series."""
    fp = (1 - rho)[:, None] / a + rho[:, None] * f
    lm = logp + np.log2(fp)
    top = lm.max(axis=1, keepdims=True)
    lse = top[:, 0] + np.log2(np.exp2(lm - top).sum(axis=1))
    return lse - lm[np.arange(len(x)), x], fp


def grad_logit(rho, x, logp, f, fp, a):
    """d code / d logit(ρ) per place."""
    p = np.exp2(logp - logp.max(axis=1, keepdims=True))
    p /= p.sum(axis=1, keepdims=True)
    df = f - 1.0 / a
    num = (p * df).sum(axis=1) / (p * fp).sum(axis=1)
    g = (num - df[np.arange(len(x)), x] / fp[np.arange(len(x)), x]) / np.log(2)
    return g * rho * (1 - rho)


def main(argv):
    apply = next((p.split("=", 1)[1] for p in argv if p.startswith("apply=")), None)
    if apply:
        ints = [int(v) for v in open(apply).read().split()]
        a_int, b_int = np.array(ints[:-1], dtype=float), ints[-1]
        for path in [p for p in argv if not p.startswith("apply=")]:
            places, _ = load(path)
            x, _, logp, f, a = arrays(places)
            q = np.array([p[5] for p in places])
            ell = q @ a_int / 2.0**24 + b_int / 2.0**16
            rho = 1 / (1 + np.exp2(-ell))
            c_sw, _ = codes(rho, x, logp, f, a)
            by, rows_of = {}, {}
            for p, cs, r in zip(places, c_sw, rho):
                e = by.setdefault(p[1], [0.0, 0.0, 0])
                e[0] += cs
                e[1] += r
                e[2] += 1
                rows_of.setdefault(p[1], set()).add(p[0])
            for k in sorted(by):
                cs, r, n = by[k]
                print(f"SWITCH_APPLY {path.split('/')[-1]} {k} rows={len(rows_of[k])} switched={cs / len(rows_of[k]):.3f} rho_mean={r / n:.3f} (bits a row)")
        return 0
    plant = "plant" in argv
    held = next((p.split("=", 1)[1] for p in argv if p.startswith("held=")), None)
    keys = next((p.split("=", 1)[1] for p in argv if p.startswith("keys=")), None)
    fitall = "fitall" in argv
    found = next((p.split("=", 1)[1] for p in argv if p.startswith("found=")), None)
    evals = next((p.split("=", 1)[1].split(",") for p in argv if p.startswith("eval=")), [])
    if keys:
        KEYS[:] = keys.split(",")
    paths = [p for p in argv if p not in ("plant", "fitall") and not p.startswith(("held=", "keys=", "found=", "eval="))]
    if not paths:
        print(__doc__)
        return 2
    data = [load(p) for p in paths]
    out_of_fit = lambda kind: held is not None and held in kind
    fit_all = [p for (places, fit_rows) in data for p in places if (fitall or p[0] in fit_rows) and not out_of_fit(p[1])]
    xf, ff, lpf, fff, a = arrays(fit_all)
    if plant:
        # the planted switch: open on the kinds the series helps on the fit half
        c1, _ = codes(np.ones(len(xf)), xf, lpf, fff, a)
        c0, _ = codes(np.zeros(len(xf)), xf, lpf, fff, a)
        help_kind = {}
        for p, d in zip(fit_all, c1 - c0):
            help_kind[p[1]] = help_kind.get(p[1], 0.0) + d
        mark = np.array([1.0 if help_kind[p[1]] < 0 else -1.0 for p in fit_all])
        ff = ff.copy()
        ff[:, 0] = mark
    mu, sd = ff.mean(axis=0), ff.std(axis=0) + 1e-9
    z = (ff - mu) / sd
    w = np.zeros(z.shape[1])
    b = 0.0
    m1, v1, mb, vb = np.zeros_like(w), np.zeros_like(w), 0.0, 0.0
    lr, b1, b2 = 0.05, 0.9, 0.999
    for step in range(1, 401):
        rho = 1 / (1 + np.exp(-(z @ w + b)))
        c, fp = codes(rho, xf, lpf, fff, a)
        gl = grad_logit(rho, xf, lpf, fff, fp, a)
        gw = z.T @ gl / len(xf) + 1e-3 * w
        gb = gl.mean()
        m1, v1 = b1 * m1 + (1 - b1) * gw, b2 * v1 + (1 - b2) * gw * gw
        mb, vb = b1 * mb + (1 - b1) * gb, b2 * vb + (1 - b2) * gb * gb
        w -= lr * (m1 / (1 - b1**step)) / (np.sqrt(v1 / (1 - b2**step)) + 1e-8)
        b -= lr * (mb / (1 - b1**step)) / (np.sqrt(vb / (1 - b2**step)) + 1e-8)
    print(f"SWITCH_FIT keys={','.join(KEYS)} places={len(xf)} fit_code_a_place={c.mean():.4f} rho_mean={rho.mean():.3f}{' planted' if plant else ''}")
    if found:
        if KEYS != ["question"]:
            print("found= takes the switch over the question alone (keys=question)")
            return 2
        a_real = w / (sd * np.log(2))
        b_bits = (b - (w * mu / sd).sum()) / np.log(2)
        ints = [int(np.clip(np.round(v * 2**24), -(2**31) + 1, 2**31 - 1)) for v in a_real] + [int(np.round(b_bits * 2**16))]
        with open(found, "w") as out:
            out.write(" ".join(str(v) for v in ints) + "\n")
        print(f"SWITCH_FOUND {found} slopes={len(ints) - 1} bias_bits={b_bits:.3f} slope_rms={np.sqrt((a_real**2).mean()):.4f}")
    if evals:
        data = data + [(load(p)[0], set()) for p in evals]
        paths = paths + evals
    for path, (places, fit_rows) in zip(paths, data):
        if fitall and path not in evals:
            continue
        read = [p for p in places if p[0] not in fit_rows or out_of_fit(p[1])]
        x, feats, logp, f, _ = arrays(read)
        if plant:
            feats = feats.copy()
            c1r, _ = codes(np.ones(len(x)), x, logp, f, a)
            feats[:, 0] = np.array([1.0 if help_kind.get(p[1], 0.0) < 0 else -1.0 for p in read])
        rho = 1 / (1 + np.exp(-(((feats - mu) / sd) @ w + b)))
        c_sw, _ = codes(rho, x, logp, f, a)
        c_her, _ = codes(np.zeros(len(x)), x, logp, f, a)
        c_ser, _ = codes(np.ones(len(x)), x, logp, f, a)
        by = {}
        rows_of = {}
        for p, s, h, se, r in zip(read, c_sw, c_her, c_ser, rho):
            e = by.setdefault(p[1], [0.0, 0.0, 0.0, 0.0, 0])
            e[0] += h
            e[1] += se
            e[2] += s
            e[3] += r
            e[4] += 1
            rows_of.setdefault(p[1], set()).add(p[0])
        tot = [0.0, 0.0, 0.0]
        nrows = 0
        for k in sorted(by):
            h, se, s, r, n = by[k]
            nr = len(rows_of[k])
            print(f"SWITCH_READ {path.split('/')[-1]} {k} rows={nr} her={h / nr:.3f} series={se / nr:.3f} switched={s / nr:.3f} rho_mean={r / n:.3f} (bits a row)")
            tot = [tot[0] + h, tot[1] + se, tot[2] + s]
            nrows += nr
        print(f"SWITCH_READ_ALL {path.split('/')[-1]} rows={nrows} her={tot[0] / nrows:.3f} series={tot[1] / nrows:.3f} switched={tot[2] / nrows:.3f} (bits a row)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
