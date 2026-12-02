#!/usr/bin/env -S python3 -I
"""A ruler on the host: the series meet's switch read from her state, fitted by the joint comparison.

Usage: python3 tools/switch_ruler.py PARTS [PARTS ...] [plant] [held=WORD] [keys=read,question,weighed]
       python3 tools/switch_ruler.py PARTS [PARTS ...] keys=question fitall found=OUT [eval=PARTS,PARTS]
       python3 tools/switch_ruler.py PARTS [PARTS ...] keys=question held=WORD runfit found=OUT
       python3 tools/switch_ruler.py PARTS [PARTS ...] apply=FIT
       python3 tools/switch_ruler.py PARTS [PARTS ...] running=FIT
       python3 tools/switch_ruler.py PARTS [PARTS ...] running=FIT gain=OUT [held=WORD] [info=bern|g2]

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


def running(fit, paths):
    """The formal thread's G18 (December 2 08:02 UTC): the switch runs along the act by Bayes, unit weight, nothing learned. At the act's
    first listed place its log-odds is the key's, ⟨a′, q̄⟩ + b (in bits); after each written place it takes that place's evidence,
    log₂ m_s(x)/p(x) = log₂ f(x) − log₂ Σ_u p(u) f(u) (m_s ∝ p f the series fully on, G7), so a place reads
    ρ_i = σ₂(⟨a′, q̄⟩ + b + Σ_(j<i) log₂(m_s(x_j)/p(x_j))). Read beside the switch held over the act (F26's): by kind, the code over the
    listed places a row, and teacher-forced at the reference's items 1 to 3 and 4 to 6 (even offsets from the act's first place)."""
    ints = [int(v) for v in open(fit).read().split()]
    a_int, b_int = np.array(ints[:-1], dtype=float), ints[-1]
    for path in paths:
        places, _ = load(path)
        x, _, logp, f, a = arrays(places)
        q = np.array([p[5] for p in places])
        ell0 = q @ a_int / 2.0**24 + b_int / 2.0**16
        held = 1 / (1 + np.exp2(-ell0))
        c_held, _ = codes(held, x, logp, f, a)
        p = np.exp2(logp - logp.max(axis=1, keepdims=True))
        p /= p.sum(axis=1, keepdims=True)
        ev = np.log2(np.maximum(f[np.arange(len(x)), x], 1e-300)) - np.log2((p * f).sum(axis=1))
        rho = np.zeros(len(x))
        ell, last = 0.0, None
        for i, pl in enumerate(places):
            if pl[0] != last:
                ell, last = ell0[i], pl[0]
            rho[i] = 1 / (1 + 2.0 ** (-ell))
            ell += ev[i]
        c_run, _ = codes(rho, x, logp, f, a)
        by = {}
        row_codes = {}
        for pl, ch, cr in zip(places, c_held, c_run):
            rc = row_codes.setdefault((pl[1], pl[0]), [0.0, 0.0])
            rc[0] += ch
            rc[1] += cr
        for pl, ch, cr, rh, rr in zip(places, c_held, c_run, held, rho):
            e = by.setdefault(pl[1], {"rows": set(), "held": 0.0, "run": 0.0, "i13": [0.0, 0.0, 0], "i46": [0.0, 0.0, 0], "rho_h": 0.0, "rho_r": 0.0, "n": 0})
            e["rows"].add(pl[0])
            e["held"] += ch
            e["run"] += cr
            e["rho_h"] += rh
            e["rho_r"] += rr
            e["n"] += 1
            off = pl[2]
            if off % 2 == 0 and off < 12:
                cell = e["i13"] if off < 6 else e["i46"]
                cell[0] += ch
                cell[1] += cr
                cell[2] += 1
        for k in sorted(by):
            e = by[k]
            nr = len(e["rows"])
            it = lambda c: f"{c[0] / max(c[2], 1):.3f}/{c[1] / max(c[2], 1):.3f}(n={c[2]})"
            # the formal thread's M9: at the field's own temperature a free write equals the reference row with probability 2^(−c), c its
            # teacher-forced code over the row (exact where every place of the row is listed), so the rows' expected whole writes are Σ 2^(−c)
            whole = [sum(2.0 ** -rc[i] for (kk, _), rc in row_codes.items() if kk == k) for i in (0, 1)]
            print(f"SWITCH_RUNNING {path.split('/')[-1]} {k} rows={nr} places={e['n']} held={e['held'] / nr:.3f} running={e['run'] / nr:.3f} (bits a row over listed places) items1-3={it(e['i13'])} items4-6={it(e['i46'])} (held/running bits a place) rho_held={e['rho_h'] / e['n']:.3f} rho_running={e['rho_r'] / e['n']:.3f} expected_whole={whole[0]:.2f}/{whole[1]:.2f}")


def found_gain(fit, paths, out, held, info="bern"):
    """The formal thread's G22 (December 2 08:18 UTC): the key's covariance at its founding, P₀ = (Σ_rows ln 2 G_row² x xᵀ + Λ)⁻¹, read on
    the founding fit's rows (each kind's alternate rows, the held kinds out) at the founded key under the running switch: G_row the act's
    covector at its log-odds (bits of code a bit of log-odds, Σ over its places, the running sum moving every place with the key by one),
    x = (q̄, 1) in bits a unit of the question's mean read, and Λ the fit's own regularizer (1e-3 a standardized slope a place, in bits).
    Written in the key's counts squared (slopes on 2^-24, the bias on 2^-16), the upper triangle by rows: `found-fovea … gained OUT`.
    With `info=bern` (the default) a row's information is its expected squared score where its act reveals its regime, ln 2 ρ₀(1 − ρ₀)
    at the founded key, in place of its observed ln 2 G²: on the fit's own rows the key stands at their optimum, so their scores are
    in-sample and read the information low (agent-inferred, December 2: on FWA0's 432 fit rows the observed form left the logit's
    spread along a row at 11.6 bits, the expected form at 3.9; the online steps read rows the fit never saw, where G² is unbiased)."""
    ints = [int(v) for v in open(fit).read().split()]
    a_int, b_int = np.array(ints[:-1], dtype=float), ints[-1]
    rows_g, rows_x, nfit, qs = [], [], 0, []
    for path in paths:
        places, fit_rows = load(path)
        keep = [i for i, p in enumerate(places) if p[0] in fit_rows and not (held and held in p[1])]
        if not keep:
            continue
        places = [places[i] for i in keep]
        x, _, logp, f, a = arrays(places)
        q = np.array([p[5] for p in places])
        ell0 = q @ a_int / 2.0**24 + b_int / 2.0**16
        p = np.exp2(logp - logp.max(axis=1, keepdims=True))
        p /= p.sum(axis=1, keepdims=True)
        ev = np.log2(np.maximum(f[np.arange(len(x)), x], 1e-300)) - np.log2((p * f).sum(axis=1))
        rho = np.zeros(len(x))
        ell, last = 0.0, None
        for i, pl in enumerate(places):
            if pl[0] != last:
                ell, last = ell0[i], pl[0]
            rho[i] = 1 / (1 + 2.0 ** (-ell))
            ell += ev[i]
        _, fp = codes(rho, x, logp, f, a)
        gb = grad_logit(rho, x, logp, f, fp, a) * np.log(2)
        by = {}
        for i, pl in enumerate(places):
            e = by.setdefault(pl[0], [0.0, q[i], 1 / (1 + 2.0 ** (-ell0[i]))])
            e[0] += gb[i]
        for g, qq, r0 in by.values():
            rows_g.append(g if info == "g2" else np.sqrt(r0 * (1 - r0)))
            rows_x.append(np.concatenate([qq, [1.0]]))
        nfit += len(places)
        qs.append(q)
    X = np.array(rows_x)
    G = np.array(rows_g)
    H = (X * (np.log(2) * G * G)[:, None]).T @ X
    sd = np.concatenate(qs).std(axis=0) + 1e-9
    lam = np.zeros(H.shape[0])
    lam[:-1] = nfit * 1e-3 * (np.log(2) * sd) ** 2
    # [the lead, December 2] a coordinate of the key's read that stands constant over every fit row (the head face's unread coordinates
    # under `headswitch`) carries no information and the key takes no step along it: its row and column of P stay at zero, and P is the
    # inverse over the coordinates that move (with the constant ones in, the regularizer alone held them and P's entries passed 2^63)
    allq = np.concatenate(qs)
    live = np.concatenate([allq.max(axis=0) > allq.min(axis=0), [True]])
    P = np.zeros_like(H)
    P[np.ix_(live, live)] = np.linalg.inv((H + np.diag(lam))[np.ix_(live, live)])
    scale = np.concatenate([np.full(len(a_int), 2.0**24), [2.0**16]])
    Pint = P * scale[:, None] * scale[None, :]
    n = Pint.shape[0]
    tri = [int(np.round(Pint[i, j])) for i in range(n) for j in range(i, n)]
    with open(out, "w") as fh:
        fh.write(" ".join(str(v) for v in tri) + "\n")
    w = np.linalg.eigvalsh(P)
    print(f"SWITCH_GAIN {out} info={info} live={int(live.sum()) - 1} rows={len(G)} places={nfit} root_info_rms={np.sqrt((G**2).mean()):.4f} rows_with_|G|>0.1={int((np.abs(G) > 0.1).sum())} bias_sd_bits={np.sqrt(P[-1, -1]):.4f} slope_sd_rms={np.sqrt(np.diag(P)[:-1][live[:-1]].mean()):.4f} eig_min={w.min():.3e} eig_max={w.max():.3e} max_entry={np.abs(Pint).max():.3e}")


def main(argv):
    run = next((p.split("=", 1)[1] for p in argv if p.startswith("running=")), None)
    gain = next((p.split("=", 1)[1] for p in argv if p.startswith("gain=")), None)
    if run and gain:
        held = next((p.split("=", 1)[1] for p in argv if p.startswith("held=")), None)
        info = next((p.split("=", 1)[1] for p in argv if p.startswith("info=")), "bern")
        found_gain(run, [p for p in argv if not p.startswith(("running=", "gain=", "held=", "info="))], gain, held, info)
        return 0
    if run:
        running(run, [p for p in argv if not p.startswith("running=")])
        return 0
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
    paths = [p for p in argv if p not in ("plant", "fitall", "runfit") and not p.startswith(("held=", "keys=", "found=", "eval="))]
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
    # [the formal thread's G55] with `runfit`, the switch the fit compares is the running one: each place's logit the key's plus the
    # act's evidence before it (log₂ f(x_j) − log₂ Σ_u p(u) f(u), summed from the row's first listed place; its path back held)
    shift = np.zeros(len(xf))
    if "runfit" in argv:
        pf = np.exp2(lpf - lpf.max(axis=1, keepdims=True))
        pf /= pf.sum(axis=1, keepdims=True)
        evf = np.log2(np.maximum(fff[np.arange(len(xf)), xf], 1e-300)) - np.log2((pf * fff).sum(axis=1))
        acc, last = 0.0, None
        for i, pl in enumerate(fit_all):
            if pl[0] != last:
                acc, last = 0.0, pl[0]
            shift[i] = np.log(2) * acc
            acc += evf[i]
    for step in range(1, 401):
        rho = 1 / (1 + np.exp(-(z @ w + b + shift)))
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
