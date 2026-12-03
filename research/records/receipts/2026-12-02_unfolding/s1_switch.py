#!/usr/bin/env python3
"""The switch between her face and the reader on the worked chains, read by field under four laws (the record §11.12, guesses S1).

usage: s1_switch.py TOOLS PANEL TRAIN_PARTS PANEL_PARTS STATE [--plant] [--split] [--lines] [--form] [--fit OUT] [--common] [--parted] [--read LINE ...]

TOOLS is the tree's `tools` directory (for `switch_ruler.py`'s reading of the rows and its series). PANEL is the worked panel (name,
question, chain; tab separated, a line feed written as backslash n). TRAIN_PARTS and PANEL_PARTS are the lead's `read-switch-parts`
rows at one state, on the worked world's training rows and on the panel; STATE is that state (or its switch line alone, as the lead writes it), read only for the switch's key (its
slopes over the key's read and its log-odds inside an act). None of the four is in the tree. `u3_fields.py` stands beside this file
and its reading of a chain's fields is run.

The joined write is the switched series, m ∝ p f′, f′ = (1 − ρ) u + ρ f. Read on the panel's chains, in bits a place and nats a step:
her face alone (ρ = 0), the series open (ρ = 1), the better of those two at each place (a switch that knew), and four laws for ρ:
(a) as built, the key over the question's read plus the sum the act runs (each written place charging log₂ f(x) − log₂ Σ p f);
(b) a key with slopes over her own read at the place beside the built key's read, no sum, fitted on the training rows by the joint
code's descent (the ruler's Adam); (c) the same fit with the act's sum in place; (d) the same fit with the sum restarted at each line's
first place; (e) with the sum restarted at each field's first place (after a space or a line feed); (f) with the act's sum heard through
a gain read from her read at the place, `logit = key + σ(⟨c, r̂⟩ + d) · sum`, fitted with the key. With `--split`, the fit takes
the ruler's alternate half of the training rows, and the other half is read by kind in bits a row (the training rows hold the
one-move acts, a copy, a reversal and a close, beside the worked products), so each law is read where an act is one move beside
where it is a chain. With `--plant`, one coordinate of her read is set to +1 at the places where the open series codes the written symbol
under her face and −1 elsewhere, on both sets of rows, and (b) must then read the panel near the better of the two (rule 11).
With `--lines`, a ruler beside the laws: the count of the panel's lines, by kind, at every place of which the written symbol is the
joined face's top under each law with the reference above it, and the count of chains that hold at every place. With `--form`, a
form place is named by the field it follows and its count from it, and a line feed by the field it ends. With `--fit OUT`, law (b)'s
fit is written to OUT as the engine's switch line in its own grains (the key's slopes over the question's read on 2^−24, the log-odds
inside an act and outside every act on 2^−16 bits, the outside one the state's own, the slopes over her read at the place on 2^−24,
and the running sum's gain, zero), and the panel is read again through those integers. With `--common`, each of the two reads is
scaled by one number (its coordinates' root mean square spread on the fit rows) where the plain fit scales each coordinate by its
own, so a coordinate that barely moves on the fit rows takes no large slope. With `--read LINE` (repeatable), a switch line
read at each place (the engine's 451 integers: the slopes over the question's read, the two log-odds, the slopes over her read,
the gain on the act's sum on 2^−16) is read as one more law through its integers. With `--parted`, the share of the chains' places at
which each law's switch stands between 0.1 and 0.9, under 0.1 and over 0.9. Prints means and counts only.
"""
import collections
import math
import os
import sys

import numpy as np

sys.path.insert(0, sys.argv[1])
import switch_ruler as sr  # noqa: E402

plant = "--plant" in sys.argv
here = os.path.dirname(os.path.abspath(__file__))
ns, argv = {}, sys.argv
sys.argv = [argv[0], argv[2]]  # `u3_fields.py` reads the panel as its first argument
exec(open(os.path.join(here, "u3_fields.py")).read().split("tabs = []")[0], ns)
sys.argv = argv
chains, fields = ns["chains"], ns["fields"]
field_of = {(name, k): lab for name, text in chains.items() if "\n" in text for k, lab in fields(text)}
if "--form" in sys.argv:  # a form place named by the field it follows and its count from it (1 the space, 2 the sign, 3 the space)
    for name, text in chains.items():
        prev, n, last = "a line's first place", 0, "nothing"
        for k, lab in fields(text) if "\n" in text else []:
            if lab == "form":
                n += 1
                field_of[(name, k)] = f"form {n} after {prev.split(' (')[0]}"
            elif lab == "line feed":
                prev, n = "a line's first place", 0
                field_of[(name, k)] = f"line feed after {last.split(' (')[0]}"
            else:
                prev, n = lab, 0
            last = lab if lab != "form" else last
steps = sum(1 for text in chains.values() if "\n" in text for line in text.split("\n")[1:] if " * " in line and " = " in line)

sr.KEYS[:] = ["read", "question"]
state = open(sys.argv[5]).read().split("\n")
try:  # a switch line on its own (the lead's `switch_*.txt`), or a whole state with the switch line four lines under the fovea's
    key = [int(v) for v in state[0].split()]
except ValueError:
    at = [k for k, line in enumerate(state) if line.startswith("fovea ")][0]
    key = [int(v) for v in state[at + 4].split()]


def read(path):
    places, _ = sr.load(path)
    x, feats, logp, f, a = sr.arrays(places)
    p = np.exp2(logp - logp.max(axis=1, keepdims=True))
    p /= p.sum(axis=1, keepdims=True)
    z = (p * f).sum(axis=1)
    fx = f[np.arange(len(x)), x]
    ev = np.where(z > 0, np.log2(np.maximum(fx, 1e-300)) - np.log2(np.maximum(z, 1e-300)), 0.0)
    q = np.array([pl[5] for pl in places])
    return places, x, feats, logp, f, a, ev, q


def sums(places, ev, x, feed, space):
    """The sum an act runs before each place, the sum restarted at each line's first place and at each field's (bits)."""
    act, line, field = np.zeros(len(ev)), np.zeros(len(ev)), np.zeros(len(ev))
    a_acc = l_acc = f_acc = 0.0
    last = None
    for i, pl in enumerate(places):
        if pl[0] != last:
            a_acc, l_acc, f_acc, last = 0.0, 0.0, 0.0, pl[0]
        act[i], line[i], field[i] = a_acc, l_acc, f_acc
        a_acc += ev[i]
        l_acc = 0.0 if x[i] == feed else l_acc + ev[i]
        f_acc = 0.0 if x[i] in (feed, space) else f_acc + ev[i]
    return act, line, field


def fit(z, shift, x, logp, f, a, gated=False):
    """The key's slopes and bias by the joint code's descent; with `gated`, the shift is heard through a gain σ(z·c + d)."""
    n = z.shape[1]
    th = np.zeros(2 * n + 2)
    th[-1] = 2.0 if gated else 0.0
    m, v = np.zeros_like(th), np.zeros_like(th)
    lr, b1, b2 = 0.05, 0.9, 0.999
    for step in range(1, 401):
        w, b, c, d = th[:n], th[n], th[n + 1:2 * n + 1], th[-1]
        g = 1 / (1 + np.exp(-np.clip(z @ c + d, -700, 700))) if gated else np.ones(len(x))
        rho = 1 / (1 + np.exp(-np.clip(z @ w + b + g * shift, -700, 700)))
        _, fp = sr.codes(rho, x, logp, f, a)
        gl = sr.grad_logit(rho, x, logp, f, fp, a)
        grad = np.zeros_like(th)
        grad[:n] = z.T @ gl / len(x) + 1e-3 * w
        grad[n] = gl.mean()
        if gated:
            gg = gl * shift * g * (1 - g)
            grad[n + 1:2 * n + 1] = z.T @ gg / len(x) + 1e-3 * c
            grad[-1] = gg.mean()
        m, v = b1 * m + (1 - b1) * grad, b2 * v + (1 - b2) * grad * grad
        th -= lr * (m / (1 - b1**step)) / (np.sqrt(v / (1 - b2**step)) + 1e-8)
    return th


def switch(th, z, shift, gated=False):
    n = z.shape[1]
    g = 1 / (1 + np.exp(-np.clip(z @ th[n + 1:2 * n + 1] + th[-1], -700, 700))) if gated else 1.0
    return 1 / (1 + np.exp(-np.clip(z @ th[:n] + th[n] + g * shift, -700, 700)))


split = "--split" in sys.argv
tp, tx, tfe, tlp, tf, a, tev, tq = read(sys.argv[3])
pp, px, pfe, plp, pf, _, pev, pq = read(sys.argv[4])
labs = [field_of.get((pl[0], pl[2])) for pl in pp]
feed = collections.Counter(int(px[i]) for i, lab in enumerate(labs) if lab and lab.startswith("line feed")).most_common(1)[0][0]
space = collections.Counter(int(px[i]) for i, lab in enumerate(labs) if lab and lab.startswith("form")).most_common(1)[0][0]
fit_rows = sr.load(sys.argv[3])[1] if split else set(pl[0] for pl in tp)
tfit = np.array([pl[0] in fit_rows for pl in tp])
c0t, c1t = sr.codes(np.zeros(len(tx)), tx, tlp, tf, a)[0], sr.codes(np.ones(len(tx)), tx, tlp, tf, a)[0]
c0, c1 = sr.codes(np.zeros(len(px)), px, plp, pf, a)[0], sr.codes(np.ones(len(px)), px, plp, pf, a)[0]
if plant:
    tfe, pfe = tfe.copy(), pfe.copy()
    tfe[:, 0] = np.where(c1t < c0t, 1.0, -1.0)
    pfe[:, 0] = np.where(c1 < c0, 1.0, -1.0)
mu, sd = tfe[tfit].mean(axis=0), tfe[tfit].std(axis=0) + 1e-9
if "--common" in sys.argv:  # one scale a read (her read at the place, the question's read): a coordinate that barely moves on the fit rows takes no large slope
    half = tfe.shape[1] // 2
    sd = np.concatenate([np.full(half, np.sqrt((sd[:half] ** 2).mean())), np.full(tfe.shape[1] - half, np.sqrt((sd[half:] ** 2).mean()))])
tz, pz = (tfe - mu) / sd, (pfe - mu) / sd
tsum, psum = sums(tp, tev, tx, feed, space), sums(pp, pev, px, feed, space)
ln2 = math.log(2)
dw = pq.shape[1]
built = lambda q, act: 1 / (1 + np.exp2(-np.clip(q @ np.array(key[:dw], dtype=float) / 2.0**24 + key[dw] / 2.0**16 + act, -1000, 1000)))

specs = (("(b) her read at the place, no sum", None, False), ("(c) with the act's sum", 0, False), ("(d) with the line's sum", 1, False),
         ("(e) with the field's sum", 2, False), ("(f) the act's sum through a gain", 0, True))
laws, tlaws = collections.OrderedDict(), collections.OrderedDict()
laws["her face alone"], tlaws["her face alone"] = (c0, np.zeros(len(px))), c0t
laws["the series open"], tlaws["the series open"] = (c1, np.ones(len(px))), c1t
laws["the better of the two"], tlaws["the better of the two"] = (np.minimum(c0, c1), (c1 < c0).astype(float)), np.minimum(c0t, c1t)
rho = built(pq, psum[0])
laws["(a) as built"], tlaws["(a) as built"] = (sr.codes(rho, px, plp, pf, a)[0], rho), sr.codes(built(tq, tsum[0]), tx, tlp, tf, a)[0]
for name, which, gated in specs:
    ts = np.zeros(len(tx)) if which is None else ln2 * tsum[which]
    ps = np.zeros(len(px)) if which is None else ln2 * psum[which]
    th = fit(tz[tfit], ts[tfit], tx[tfit], tlp[tfit], tf[tfit], a, gated)
    rho = switch(th, pz, ps, gated)
    laws[name] = (sr.codes(rho, px, plp, pf, a)[0], rho)
    tlaws[name] = sr.codes(switch(th, tz, ts, gated), tx, tlp, tf, a)[0]

if "--fit" in sys.argv:
    th = fit(tz[tfit], np.zeros(int(tfit.sum())), tx[tfit], tlp[tfit], tf[tfit], a)
    n = tz.shape[1]
    w = th[:n] / sd / ln2  # bits a unit of the raw read
    bias = (th[n] - (th[:n] * mu / sd).sum()) / ln2
    here_, quest = np.rint(w[:n - dw] * 2.0**24).astype(np.int64), np.rint(w[n - dw:] * 2.0**24).astype(np.int64)
    line = list(quest) + [int(np.rint(bias * 2.0**16)), key[dw + 1]] + list(here_) + [0]
    open(sys.argv[sys.argv.index("--fit") + 1], "w").write(" ".join(str(int(v)) for v in line) + "\n")
    logit = (pfe[:, n - dw:] @ quest + pfe[:, :n - dw] @ here_) / 2.0**24 + line[dw] / 2.0**16
    rho = 1 / (1 + np.exp2(-np.clip(logit, -1000, 1000)))
    laws["(i) law (b) through the file's integers"] = (sr.codes(rho, px, plp, pf, a)[0], rho)
    tl = (tfe[:, n - dw:] @ quest + tfe[:, :n - dw] @ here_) / 2.0**24 + line[dw] / 2.0**16
    tlaws["(i) law (b) through the file's integers"] = sr.codes(1 / (1 + np.exp2(-np.clip(tl, -1000, 1000))), tx, tlp, tf, a)[0]
    print(f"fit written: {len(line)} integers; slopes over her read at the place: largest {int(np.abs(here_).max())}, over the question's read: largest {int(np.abs(quest).max())}; log-odds inside an act {line[dw] / 2.0**16:.2f} bits, outside {line[dw + 1] / 2.0**16:.2f}")
reads = 0
for j, arg in enumerate(sys.argv):  # `--read FILE`: a switch line read at each place, read through its integers with its gain on the act's sum
    if arg == "--read":
        v = [int(t) for t in open(sys.argv[j + 1]).read().split("\n")[0].split()]
        nf = pfe.shape[1]
        if len(v) != 2 * dw + 3 or nf != 2 * dw:
            sys.exit(f"--read {sys.argv[j + 1]}: {len(v)} entries, not the placed line of {2 * dw + 3}")
        look = lambda fe, act: 1 / (1 + np.exp2(-np.clip(fe[:, dw:] @ np.array(v[:dw], dtype=float) / 2.0**24 + v[dw] / 2.0**16
                                                         + fe[:, :dw] @ np.array(v[dw + 2:2 * dw + 2], dtype=float) / 2.0**24
                                                         + v[-1] / 2.0**16 * act, -1000, 1000)))
        reads += 1
        name = f"(r{reads}) " + os.path.basename(sys.argv[j + 1])
        rho = look(pfe, psum[0])
        laws[name] = (sr.codes(rho, px, plp, pf, a)[0], rho)
        tlaws[name] = sr.codes(look(tfe, tsum[0]), tx, tlp, tf, a)[0]

keep = np.array([lab is not None for lab in labs])
short = lambda n: n.split(" ")[0] if n.startswith("(") else n.split(" ")[1][:6]
print(f"{'planted: ' if plant else ''}fit rows {len(fit_rows)} ({int(tfit.sum())} places){', the alternate half' if split else ''}; panel chains' places {int(keep.sum())}, steps {steps}; classes: line feed {feed}, space {space}; the key's log-odds inside an act {key[dw] / 2.0**16:.2f} bits")
print(f"{'law':40s} bits a place  nats a step   switch mean")
for name, (c, rho) in laws.items():
    print(f"{name:40s}   {c[keep].mean():7.3f}     {c[keep].sum() * ln2 / steps:7.2f}      {rho[keep].mean():6.3f}")
if "--parted" in sys.argv:
    print("\nhow far each law's switch parts into shut and open over the chains' places: the share between 0.1 and 0.9, under 0.1, over 0.9")
    for name, (c, rho) in laws.items():
        r = rho[keep]
        print(f"{name:40s}   {((r > 0.1) & (r < 0.9)).mean():6.3f}  {(r <= 0.1).mean():6.3f}  {(r >= 0.9).mean():6.3f}")
if split:
    print("\nthe training rows' other half, bits a row by kind")
    kinds = sorted(set(pl[1] for pl in tp))
    print(f"{'kind':20s}  rows " + " ".join(f"{short(n):>7s}" for n in tlaws))
    for kind in kinds:
        idx = np.array([pl[1] == kind and pl[0] not in fit_rows for pl in tp])
        rows = len(set(pl[0] for pl in tp if pl[1] == kind and pl[0] not in fit_rows))
        print(f"{kind:20s} {rows:5d} " + " ".join(f"{tlaws[n][idx].sum() / max(rows, 1):7.2f}" for n in tlaws))
print("\nbits a place by field; then each law's mean switch")
print(f"{'field':66s} places " + " ".join(f"{short(n):>7s}" for n in laws))
for lab in sorted(set(l for l in labs if l)):
    idx = np.array([l == lab for l in labs])
    print(f"{lab[:66]:66s} {int(idx.sum()):5d}  " + " ".join(f"{laws[n][0][idx].mean():7.3f}" for n in laws) + "   |  " + " ".join(f"{laws[n][1][idx].mean():5.2f}" for n in list(laws)[3:]))

if "--lines" in sys.argv:
    def kind_of(line):
        if " = " in line:
            return "a product record" if " * " in line else "a sum record"
        return "a state line" if " * " in line else "the answer line"
    print("\na ruler: lines, by kind, whose every place has the written symbol as the joined face's top (the reference above each line)")
    where = collections.defaultdict(list)
    for i, pl in enumerate(pp):
        if keep[i]:
            where[(pl[0], chains[pl[0]][:pl[2]].count("\n"))].append(i)
    kinds = ["a state line", "a product record", "a sum record", "the answer line"]
    total = collections.Counter(kind_of(chains[n].split("\n")[l]) for n, l in where)
    names = sorted(set(n for n, _ in where))
    print(f"{'law':40s} " + " ".join(f"{k + ' /' + str(total[k]):>22s}" for k in kinds) + f" {'chains /' + str(len(names)):>12s}")
    for name, (c, rho) in laws.items():
        fp = (1 - rho)[:, None] / a + rho[:, None] * pf
        hit = (plp + np.log2(fp)).argmax(axis=1) == px
        whole = collections.Counter()
        broken = set()
        for (n, l), idx in where.items():
            if hit[idx].all():
                whole[kind_of(chains[n].split("\n")[l])] += 1
            else:
                broken.add(n)
        print(f"{name:40s} " + " ".join(f"{whole[k]:22d}" for k in kinds) + f" {len(names) - len(broken):12d}")
