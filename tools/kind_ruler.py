#!/usr/bin/env -S python3 -I
"""A ruler on the host: the fovea's kinds weighed by the question alone, fitted by the joint code under the running switch.

Usage: python3 tools/kind_ruler.py SWITCH PARTS [PARTS ...] [held=WORD] [steps=N] [found=OUT] [fixbias=C0,C1] [head] [owncentres] [stop] [calibrate]

PARTS is `athena host complete-language read-kind-parts`'s output (per reference place: the row's label, the place's offset from the
act's first place, the written symbol, her own face's codes on 2^-20 bits, the question's mean read on 2^-16, and each of the fovea's
hypotheses at the place as `class:evidence:kind`, its evidence on 2^-20 bits without the kinds' log-weights, its kind 0 a held lag, 1 a
mirror, 2 + h a centre of the prior). SWITCH is the switch's line in the engine's units (its slopes over the question on 2^-24, its bias
on 2^-16), applied unchanged and run along each act (the formal thread's G18).

The fovea's face at a place: each hypothesis weighs `2^(e + ℓ_k)` against the no-source hypothesis's `2^0`, `ℓ_k = ⟨a′_k, z(q̄)⟩ + b_k`
(bits; `z` the question's mean read standardized on the fit rows), its shares by class over the total, the no-source share spread over
the alphabet. Joined with her face as the switched series `m ∝ p ((1 − ρ) u + ρ f)`, ρ run along the act by its evidence `log₂ f(x) −
log₂ Σ p f`. The kinds' key is fitted by the joint code's own descent (its covector at `ℓ_k`, `ρ Σ_u c(u)(F_k(u) − W_k f(u))/f′(u)`, M7b;
the running switch's path held, as the engine holds it) by full-batch Adam on the fit rows (each kind's alternate rows, the held kinds
out), and read: the lowercase reversals item by item at ρ = 1 and running, their whole rows, `Σ_rows 2^(−c_row)` (the formal thread's
M9), capital reversals' first item, and every kind's read rows. A ruler: nothing is trained in the machine. Why (the formal thread's
G21, December 2 08:18 UTC): her read at the act's place carries the set into the kinds' key as it did into the switch's (G10), so the
mirror's weight at a lowercase reversal's first items is turned down; read from the question alone, the key carries what a reversal is.
"""
import sys

import numpy as np

HEAD = False
OWN_CENTRES = False
# [the lead, December 2, the formal thread's E1] `units=UB`: the kinds from UB on (the units' edges and the run begun at an edge) read her
# read at the place (`read-kind-parts … reads`, last on each line) in place of the question, their question's slopes held at zero
UNITS = None


def load(path):
    rows = []
    for line in open(path):
        w = line.rstrip("\n").split("\t")
        label, off, x = w[0], int(w[1]), int(w[2])
        kind = ":".join(label.split(":")[:2])
        cp = np.array(w[3].split(), dtype=float) / 2.0**20
        q = np.array(w[4].split(), dtype=float) / 65536.0
        hyps = []
        if len(w) > 5 and w[5].strip():
            for tok in w[5].split():
                parts = tok.split(":")
                hyps.append((int(parts[0]), float(parts[1]) / 2.0**20, int(parts[2])) + ((int(parts[3]),) if len(parts) > 3 else ()))
        terms = np.array(w[6].split(), dtype=float) / 65536.0 if len(w) > 6 and w[6].strip() else None
        qh = np.array(w[7].split(), dtype=float) / 65536.0 if len(w) > 7 and w[7].strip() else None
        edges = tuple(int(v) for v in w[8].split()[:4]) if len(w) > 8 and w[8].strip() else None
        reads = np.array(w[-1].split(), dtype=float) / 65536.0 if UNITS is not None and len(w) > 9 else None
        rows.append((label, kind, off, x, cp, q, hyps, terms, qh, edges, reads))
    seen, fit = {}, set()
    for label, kind, *_ in rows:
        if label in fit or any(label == r for r in seen.get(kind, [])):
            continue
        seen.setdefault(kind, []).append(label)
        if len(seen[kind]) % 2 == 1:
            fit.add(label)
    return rows, fit


class Places:
    def __init__(self, places, K):
        self.places = places
        self.n = len(places)
        self.A = len(places[0][4])
        self.x = np.array([p[3] for p in places])
        self.q = np.array([p[5] for p in places])
        # the kinds' key's operand: the question's head's mean read where the dump carries it (`head`), else the question's whole
        self.qk = np.array([p[8] if (HEAD and p[8] is not None) else p[5] for p in places])
        # her read at the place, the unit kinds' key's operand
        self.rk = np.array([p[10] if (UNITS is not None and p[10] is not None) else p[5] for p in places])
        logp = -np.array([p[4] for p in places])
        p = np.exp2(logp - logp.max(axis=1, keepdims=True))
        self.p = p / p.sum(axis=1, keepdims=True)
        hp, hc, he, hk = [], [], [], []
        for i, pl in enumerate(places):
            for c, e, k, *_ in pl[6]:
                if c < self.A and k < K:
                    hp.append(i)
                    hc.append(c)
                    he.append(e)
                    hk.append(k)
        self.hp, self.hc, self.he, self.hk = np.array(hp, dtype=int), np.array(hc, dtype=int), np.array(he), np.array(hk, dtype=int)
        self.has = np.zeros(self.n, dtype=bool)
        self.has[self.hp] = True
        self.labels = [p[0] for p in places]

    def face(self, ell):
        """The fovea's face f [n, A] and each hypothesis's weight over its total, from the kinds' log-weights ell [n, K] (bits)."""
        le = self.he + ell[self.hp, self.hk]
        top = np.zeros(self.n)
        np.maximum.at(top, self.hp, le)
        w = np.exp2(le - top[self.hp])
        none = np.exp2(-top)
        tot = none.copy()
        np.add.at(tot, self.hp, w)
        wz = w / tot[self.hp]
        f = np.zeros((self.n, self.A))
        np.add.at(f, (self.hp, self.hc), wz)
        f += (none / tot)[:, None] / self.A
        return f, wz

    def run_rho(self, f, ell0):
        """ρ run along each act from the key's log-odds ell0 [n] (bits) by each place's evidence."""
        ev = np.log2(np.maximum(f[np.arange(self.n), self.x], 1e-300)) - np.log2((self.p * f).sum(axis=1))
        ev[~self.has] = 0.0
        rho = np.zeros(self.n)
        ell, last = 0.0, None
        for i, lab in enumerate(self.labels):
            if lab != last:
                ell, last = ell0[i], lab
            rho[i] = 1 / (1 + 2.0 ** (-ell))
            ell += ev[i]
        return rho

    def codes(self, f, rho):
        rho = np.where(self.has, rho, 0.0)
        fp = (1 - rho)[:, None] / self.A + rho[:, None] * f
        m = self.p * fp
        m /= m.sum(axis=1, keepdims=True)
        return -np.log2(np.maximum(m[np.arange(self.n), self.x], 1e-300)), m, fp, rho

    def own_centres(self, wz, f, K):
        """d (−log₂ f(x)) / d ell_k = W_k − F_k(x)/f(x) [n, K], zero where the fovea weighs nothing."""
        W = np.zeros((self.n, K))
        np.add.at(W, (self.hp, self.hk), wz)
        on = self.hc == self.x[self.hp]
        Fx = np.zeros((self.n, K))
        np.add.at(Fx, (self.hp[on], self.hk[on]), wz[on])
        fx = np.maximum(f[np.arange(self.n), self.x], 1e-300)
        out = W - Fx / fx[:, None]
        out[~self.has] = 0.0
        return out

    def centre_share(self, wz, K):
        """the centres' share of the fovea's face at each place, Σ_(k ≥ 2) W_k."""
        W = np.zeros((self.n, K))
        np.add.at(W, (self.hp, self.hk), wz)
        return W[:, 2:].sum(axis=1)

    def grad_ell(self, f, wz, rho, m, fp, K):
        """d code (bits) / d ell_k (bits) [n, K], the running switch held."""
        c = m.copy()
        c[np.arange(self.n), self.x] -= 1.0
        s2 = (c * f / fp).sum(axis=1)
        t = c[self.hp, self.hc] / fp[self.hp, self.hc] * wz
        s1 = np.zeros((self.n, K))
        np.add.at(s1, (self.hp, self.hk), t)
        W = np.zeros((self.n, K))
        np.add.at(W, (self.hp, self.hk), wz)
        return rho[:, None] * (s1 - W * s2[:, None])


def main(argv):
    if len(argv) < 2:
        print(__doc__)
        return 2
    ints = [int(v) for v in open(argv[0]).read().split()]
    a_sw, b_sw = np.array(ints[:-1], dtype=float), ints[-1]
    global HEAD, OWN_CENTRES, UNITS
    HEAD = "head" in argv
    UNITS = next((int(p.split("=", 1)[1]) for p in argv if p.startswith("units=")), None)
    OWN_CENTRES = "owncentres" in argv
    held = next((p.split("=", 1)[1] for p in argv if p.startswith("held=")), None)
    steps = int(next((p.split("=", 1)[1] for p in argv if p.startswith("steps=")), "300"))
    paths = [p for p in argv[1:] if "=" not in p and p not in ("calibrate", "head", "owncentres", "stop")]
    data = [load(p) for p in paths]
    K = 1 + max(h[2] for rows, _ in data for r in rows for h in r[6])
    if "stop" in argv:
        stop_read(paths, data, K, a_sw, b_sw)
        return 0
    if "calibrate" in argv:
        # the field's own kinds' log-weights (read from her read and the question): the ruler's reproduction of the state's own reads
        for path, (rows, _) in zip(paths, data):
            pl = Places(rows, K)
            ell = np.array([r[7][:K] if r[7] is not None and len(r[7]) >= K else np.zeros(K) for r in rows])
            e0 = pl.q @ a_sw / 2.0**24 + b_sw / 2.0**16
            f, _ = pl.face(ell)
            rho = pl.run_rho(f, e0)
            report(path, rows, pl, f, rho, "KIND_CALIBRATE")
        return 0
    out_of_fit = lambda kind: held is not None and held in kind
    fit_places = [r for rows, fit in data for r in rows if r[0] in fit and not out_of_fit(r[1])]
    fp_ = Places(fit_places, K)
    mu, sd = fp_.qk.mean(axis=0), fp_.qk.std(axis=0) + 1e-9
    mu_r, sd_r = fp_.rk.mean(axis=0), fp_.rk.std(axis=0) + 1e-9
    D = fp_.qk.shape[1]
    unit = np.array([UNITS is not None and k >= UNITS for k in range(K)])
    Wt = np.zeros((K, D))
    B = np.zeros(K)
    m1w, v1w, m1b, v1b = np.zeros_like(Wt), np.zeros_like(Wt), np.zeros_like(B), np.zeros_like(B)
    lr, b1, b2 = 0.05, 0.9, 0.999
    # `fixbias=C0,C1`: the held lags' and the mirrors' biases fixed (bits), their slopes over the question uncentred, so outside every act
    # (no question) their log-weights stand where the state holds them; the centres, which stand only inside an act, keep a free bias
    fixb = next((p.split("=", 1)[1] for p in argv if p.startswith("fixbias=")), None)
    # [the lead, December 2] an entry `-` leaves that kind's bias free (`fixbias=0,0,-,-,-,-,-,0`: the close's held at zero, as the engine
    # keeps no slot for it, beside the held lags' and the mirrors')
    entries = fixb.split(",") if fixb else []
    fix_mask = np.array([v != "-" for v in entries], dtype=bool)
    fixed = np.array([float(v) if v != "-" else 0.0 for v in entries]) if fixb else None
    centre = np.ones((K, 1))
    if fixed is not None:
        centre[: len(fixed)][fix_mask] = 0.0
        mu_k = mu[None, :] * centre
    else:
        mu_k = np.repeat(mu[None, :], K, axis=0)
    # the unit kinds' operand is her read at the place, centred and scaled on the fit rows
    mu_k = np.where(unit[:, None], mu_r[None, :], mu_k)
    sd_k = np.where(unit[:, None], sd_r[None, :], sd[None, :])

    def zz_of(pl):
        x = np.where(unit[None, :, None], pl.rk[:, None, :], pl.qk[:, None, :])
        return (x - mu_k[None, :, :]) / sd_k[None, :, :]

    def ells(pl):
        return np.einsum("nkd,kd->nk", zz_of(pl), Wt) + B

    ell0 = fp_.q @ a_sw / 2.0**24 + b_sw / 2.0**16
    if fixed is not None:
        B[: len(fixed)][fix_mask] = fixed[fix_mask]
    for step in range(1, steps + 1):
        ell = ells(fp_)
        f, wz = fp_.face(ell)
        rho = fp_.run_rho(f, ell0)
        c, m, fpp, rho2 = fp_.codes(f, rho)
        ge = fp_.grad_ell(f, wz, rho2, m, fpp, K)
        if OWN_CENTRES:
            # the fovea's own comparison at the centres (the engine's `own-centres`; the formal thread's G29): each centre's covector of the
            # fovea's own code of the written symbol, W_k − F_k(x)/f(x), wherever the fovea weighs hypotheses
            ge[:, 2:] += fp_.own_centres(wz, f, K)[:, 2:]
        gw = np.einsum("nk,nkd->kd", ge, zz_of(fp_)) / fp_.n + 1e-3 * Wt
        # the founding's finite quality (the formal thread, 08:53 UTC): a centre that always reads the reference on the moved sets climbs
        # toward a store at rest; the fit's own prior holds the biases as it holds the slopes
        gb = ge.mean(axis=0) + 1e-3 * B
        m1w, v1w = b1 * m1w + (1 - b1) * gw, b2 * v1w + (1 - b2) * gw * gw
        m1b, v1b = b1 * m1b + (1 - b1) * gb, b2 * v1b + (1 - b2) * gb * gb
        Wt -= lr * (m1w / (1 - b1**step)) / (np.sqrt(v1w / (1 - b2**step)) + 1e-8)
        B -= lr * (m1b / (1 - b1**step)) / (np.sqrt(v1b / (1 - b2**step)) + 1e-8)
        if fixed is not None:
            B[: len(fixed)][fix_mask] = fixed[fix_mask]
        if step == 1 or step % 50 == 0:
            print(f"KIND_FIT step={step} code_a_place={c.mean():.4f} biases={' '.join(f'{v:.2f}' for v in B)}", flush=True)
    found = next((p.split("=", 1)[1] for p in argv if p.startswith("found=")), None)
    if found:
        # the engine's weighing under `asked question`: each kind's row [her read's slopes at zero (D), the question's (D)], then the held
        # lags' and the mirrors' biases on 2^-16 bits; a second line, each centre's bias added to its prior (on 2^-16 bits)
        a_real = Wt / sd_k
        b_bits = B - (Wt * (mu_k / sd_k)).sum(axis=1)
        clip = lambda v: int(np.clip(np.round(v), -(2**31) + 1, 2**31 - 1))
        rows_out = []
        for k in range(K):
            if unit[k]:
                rows_out.extend([clip(v * 2**24) for v in a_real[k]] + [0] * D)
            else:
                rows_out.extend([0] * D + [clip(v * 2**24) for v in a_real[k]])
        rows_out.extend([clip(b_bits[0] * 2**16), clip(b_bits[1] * 2**16)])
        with open(found, "w") as fh:
            fh.write(" ".join(str(v) for v in rows_out) + "\n")
            fh.write(" ".join(str(clip(b * 2**16)) for b in b_bits[2:]) + "\n")
        print(f"KIND_FOUND {found} kinds={K} width={D} biases_bits={' '.join(f'{v:.2f}' for v in b_bits)} slope_rms={np.sqrt((a_real**2).mean()):.4f}")
    for path, (rows, fit) in zip(paths, data):
        read = [r for r in rows if r[0] not in fit or out_of_fit(r[1])]
        pl = Places(read, K)
        e0 = pl.q @ a_sw / 2.0**24 + b_sw / 2.0**16
        ell = ells(pl)
        f, wz = pl.face(ell)
        rho = pl.run_rho(f, e0)
        report(path, read, pl, f, rho, "KIND_READ")
        cs = pl.centre_share(wz, K)
        for k in sorted({r[1] for r in read}):
            i1 = [i for i, r in enumerate(read) if r[1] == k and r[2] == 0]
            if i1 and "copy" in k:
                print(f"KIND_CENTRES {path.split('/')[-1]} {k} item1_centre_share={cs[i1].mean():.3f}")
    return 0


def stop_read(paths, data, K, a_sw, b_sw):
    """The formal thread's G31 (December 2 09:33 UTC): each move row read as a training stream holds it (`read-kind-parts … head stop`: a
    line end before its question and after its reference), the fovea's hypotheses three ways, the kinds at the state's own log-weights:
    (a) as built; (b) the edges released, an act's hypotheses reading only its operand span [head end, operand end); (c) released and
    closed, a hypothesis whose next read leaves the span (a mirror or a centre at the head's end less one, a held lag at the operand's
    end) reading instead the place before the question, its class the line end, with its own evidence as a kind of its own at zero.
    Read by kind: the stop place's code alone and the answer places', bits a row, and Σ 2^(−c) with the stop and without."""
    for path, (rows, _) in zip(paths, data):
        out = {}
        for variant in ("built", "released", "closed", "restricted", "spent"):
            places = []
            spent_from = {}
            for r in rows:
                label, kind, off, x, cp, q, hyps, terms, qh, edges = r
                if edges is None:
                    raise SystemExit("a dump without its edges: read-kind-parts … head stop")
                q0, end, tail, frm = edges
                close_class = None
                new = []
                for h in hyps:
                    c, e, k = h[0], h[1], h[2]
                    at = h[3] if len(h) > 3 else None
                    if variant == "built" or at is None or end <= at < tail:
                        new.append((c, e, k))
                    elif variant == "closed" and ((k != 0 and at == end - 1) or (k == 0 and at == tail)):
                        new.append(("close", e, K))
                    elif variant in ("restricted", "spent") and off >= 0 and ((k == 0 and at == tail and at - off == end) or (k != 0 and at == end - 1 and at + off == tail - 1)):
                        # (the formal thread's G33) only the run that mapped the act's first place onto the span's opposite edge closes it: a
                        # held lag that read the head's end there, a mirror or a centre that read the operand's last place
                        new.append(("close", e, K))
                # (the formal thread's G35) a source read whole is spent: from the close on, within the act, no hypothesis reads the operand
                if variant == "spent":
                    if any(c == "close" for c, _, _ in new):
                        spent_from.setdefault(label, off)
                    if label in spent_from and off >= spent_from[label]:
                        new = [h for h in new if h[0] == "close"]
                ell = r[7][:K] if r[7] is not None and len(r[7]) >= K else np.zeros(K)
                places.append([label, kind, off, x, cp, q, new, ell])
            # the line end's class: the stop place's written symbol (each row's last place)
            last = {}
            for p in places:
                last[p[0]] = p[3]
            for p in places:
                p[6] = [(last[p[0]] if c == "close" else c, e, k) for c, e, k in p[6]]
            K2 = K + 1
            pl = Places([tuple(p[:7]) + (None, None) for p in places], K2)
            ell = np.array([np.concatenate([p[7], [0.0]]) for p in places])
            e0 = pl.q @ a_sw / 2.0**24 + b_sw / 2.0**16
            f, _ = pl.face(ell)
            rho = pl.run_rho(f, e0)
            c, *_ = pl.codes(f, rho)
            stop_off = {}
            for p in places:
                stop_off[p[0]] = max(stop_off.get(p[0], 0), p[2])
            by = {}
            for i, p in enumerate(places):
                e = by.setdefault(p[1], {})
                row = e.setdefault(p[0], [0.0, 0.0])
                row[1 if p[2] == stop_off[p[0]] else 0] += c[i]
            out[variant] = by
        for k in sorted(out["built"]):
            line = []
            for v in ("built", "released", "closed", "restricted", "spent"):
                rws = np.array(list(out[v][k].values()))
                ans, st = rws[:, 0], rws[:, 1]
                line.append(f"{v}: stop={st.mean():.3f} answer={ans.mean():.3f} whole_with_stop={np.exp2(-(ans + st)).sum():.2f} answers_only={np.exp2(-ans).sum():.2f}")
            print(f"STOP_READ {path.split('/')[-1]} {k} rows={len(out['built'][k])} " + " | ".join(line))


def report(path, read, pl, f, rho, tag):
    if True:
        c_run, *_ = pl.codes(f, rho)
        c_one, *_ = pl.codes(f, np.ones(pl.n))
        by = {}
        for i, r in enumerate(read):
            e = by.setdefault(r[1], {"rows": {}, "items": {}})
            e["rows"][r[0]] = e["rows"].get(r[0], 0.0) + c_run[i]
            if r[2] % 2 == 0 and r[2] < 12:
                it = e["items"].setdefault(r[2] // 2 + 1, [0.0, 0.0, 0.0, 0])
                it[0] += c_run[i]
                it[1] += c_one[i]
                it[2] += rho[i]
                it[3] += 1
        for k in sorted(by):
            e = by[k]
            rc = np.array(list(e["rows"].values()))
            items = " ".join(f"i{j}={v[0] / v[3]:.3f}/{v[1] / v[3]:.3f}/rho{v[2] / v[3]:.2f}" for j, v in sorted(e["items"].items()) if v[3])
            print(f"{tag} {path.split('/')[-1]} {k} rows={len(rc)} running={rc.mean():.3f} (bits a row) expected_whole={np.exp2(-rc).sum():.2f} items(running/rho1/rho)={items}")


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
