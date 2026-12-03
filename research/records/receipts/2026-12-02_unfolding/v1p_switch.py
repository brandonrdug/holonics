#!/usr/bin/env python3
"""The switch between her face and the reader on the rules line, fitted where an act begins inside a unit beside where it begins at a chain's first place (guess V1p).

usage: v1p_switch.py TOOLS STATE fit=ROWS:PARTS[,ROWS:PARTS ...] read=ROWS:PARTS[,ROWS:PARTS ...] [out=FIT] [cache=DIR] [parse] [plant] [common] [nosum]

TOOLS is the tree's `tools` directory (`switch_ruler.py`'s reading of the rows and its series). STATE is the state the parts
were read at, read only for the switch's key as built (its slopes over the question's read and its log-odds inside an act). Each
ROWS is a file of rows (name, prompt, reference; tab separated, a line feed written as backslash n) and PARTS the lead's
`read-switch-parts` rows on it at STATE. None of them is in the tree. `u3_fields.py` stands beside this file and its reading of a
chain's fields is run. A row whose name ends in `:aK` is an ask (its act begins after `x * m = ` or `p + c = `, inside her unit);
any other row named `rules:` is a chain, its act begun at the chain's first place. A row of any other name (the line's other
training rows and panels: a move, a close, a line of code) is read by its kind, the first two fields of its name, and its ROWS
may be `-`: such rows are read in bits a row and by the rows whose every place has the written symbol as the joined face's top.
`nosum` leaves law (c) out.

The joined write is the switched series, m ∝ p f′, f′ = (1 − ρ) u + ρ f. The `fit=` rows fit the switch by the joint code's
descent (the ruler's Adam, as `s1_switch.py`), and the `read=` rows are read, in bits a place, under: her face alone (ρ = 0),
the series open (ρ = 1), the better of the two at each place (a switch that knew), and
  (a) as built: the key over the question's read plus the sum the act runs, zero at the act's first place;
  (b) her read at the place beside the question's read, no sum (S1's law, the engine's `placed` with the sum's gain at zero);
  (h) her read at the place alone, the question's slopes at zero: a switch that cannot tell two openings of one text apart;
  (c) law (b) with the act's sum in place.
A place of an ask is named by its count in the answer and by whether the table's answer is base ten's; a place of a chain by
its line's field. Beside the codes, for (a), (b), (h) and (c): the mean switch and the share of places where it stands at 0.8 or
more. Two rulers follow: the asks whose every place has the written symbol as the joined face's top, and the chains' lines
that do, by kind, with the chains whole. With `out=FIT`, laws (b) and (h) are written as the engine's switch lines in its own
grains (FIT and FIT.h, and FIT.c for law (c) with the sum's gain at one: the key's slopes over the question's read on 2^−24, the log-odds inside an act and outside every act on
2^−16 bits, the outside one the state's own, the slopes over her read at the place on 2^−24, and the running sum's gain, zero)
and the read rows are read again through those integers. With `plant`, one coordinate of her read is set to +1 at the places
where the open series codes the written symbol under her face and −1 elsewhere, on every file, and (b) and (h) must then read
near the better of the two (rule 11). With `common`, each read is scaled by one number as in `s1_switch.py`. With
`cache=DIR`, each PARTS file's arrays are kept in DIR after their first reading and taken from there afterwards, and with `parse`
the script stops once the first file not yet in DIR is read (a host that gives a command three minutes reads a file a call).
Prints means and counts only.
"""
import collections
import math
import os
import sys

import numpy as np

sys.path.insert(0, sys.argv[1])
import switch_ruler as sr  # noqa: E402

NL = "\\n"
opts = dict(v.split("=", 1) for v in sys.argv[3:] if "=" in v)
flags = set(v for v in sys.argv[3:] if "=" not in v)
here = os.path.dirname(os.path.abspath(__file__))
ns, argv = {}, sys.argv
sys.argv = [argv[0], os.devnull]
exec(open(os.path.join(here, "u3_fields.py")).read().split("tabs = []")[0], ns)
sys.argv = argv
fields = ns["fields"]

sr.KEYS[:] = ["read", "question"]
state = open(sys.argv[2]).read().split("\n")
at = [k for k, line in enumerate(state) if line.startswith("fovea ")][0]
key = [int(v) for v in state[at + 4].split()]
ln2 = math.log(2)


def ten_says(e):
    x, op, y = e.split(" ")
    return str(int(x) * int(y) if op == "*" else int(x) + int(y))


def labels(rows_path, places):
    """A label for each place: an ask's by its count in the answer and whether the table's answer is base ten's, a chain's by its
    field, and a place of a row that is not the rules world's by the row's kind."""
    text = {}
    if rows_path != "-":
        for line in open(rows_path):
            w = line.rstrip("\n").split("\t")
            if w[0].startswith("rules:") and len(w) == 3:
                text[w[0]] = (w[1].replace(NL, "\n"), w[2].replace(NL, "\n"))
    field_of, out = {}, []
    for name, k in places:
        if name not in text:
            kind = ":".join(name.split(":")[:2])
            out.append((f"row, {kind}", "row", name, kind, None))
            continue
        prompt, ref = text[name]
        radix = "radix seven" if ":r7-" in name else "trained radices"
        if name.split(":")[-1].startswith("a") or "\n" not in ref:
            e = prompt.split("\n")[-1][:-3]
            same = "base ten's too" if ten_says(e) == ref else "not base ten's"
            out.append((f"ask, {radix}, the table's answer {same}: place {min(k, 1) + 1}{' on' if k > 1 else ''}", "ask", name, radix, same))
        else:
            if name not in field_of:
                field_of[name] = dict(fields(ref))
            out.append((f"chain, {radix}: {field_of[name].get(k, 'the line feed after the question')}", "chain", name, radix, ref))
    return out


def parts(parts_path):
    """A PARTS file's arrays: each place's row and count, its written symbol, her read and the question's, her face's codes and the reader's face."""
    tag = os.path.basename(os.path.dirname(os.path.abspath(parts_path))) + "_" + os.path.basename(parts_path)  # two folders hold files of one name
    npz = os.path.join(opts["cache"], tag + ".npz") if "cache" in opts else None
    if npz and os.path.exists(npz):
        z = np.load(npz)
        return [str(v) for v in z["label"]], z["place"], z["x"], z["feats"], z["logp"], z["f"], int(z["a"])
    if "parse" in flags and parts.done:
        sys.exit(0)
    places, _ = sr.load(parts_path)
    x, feats, logp, f, a = sr.arrays(places)
    label, place = [pl[0] for pl in places], np.array([pl[2] for pl in places])
    if npz:
        np.savez(npz, label=np.array(label), place=place, x=x, feats=feats, logp=logp, f=f, a=a)
        parts.done = True
        print(f"read {os.path.basename(parts_path)}: {len(x)} places", file=sys.stderr)
    return label, place, x, feats, logp, f, a


parts.done = False


def read(pair):
    rows_path, parts_path = pair.split(":", 1)
    label, place, x, feats, logp, f, a = parts(parts_path)
    p = np.exp2(logp - logp.max(axis=1, keepdims=True))
    p /= p.sum(axis=1, keepdims=True)
    z = (p * f).sum(axis=1)
    fx = f[np.arange(len(x)), x]
    ev = np.where(z > 0, np.log2(np.maximum(fx, 1e-300)) - np.log2(np.maximum(z, 1e-300)), 0.0)
    half = feats.shape[1] // 2
    q = feats[:, half:]
    act, acc, last = np.zeros(len(ev)), 0.0, None
    for i, name in enumerate(label):
        if name != last:
            acc, last = 0.0, name
        act[i] = acc
        acc += ev[i]
    c0, c1 = sr.codes(np.zeros(len(x)), x, logp, f, a)[0], sr.codes(np.ones(len(x)), x, logp, f, a)[0]
    feats = feats.copy()
    if "plant" in flags:
        feats[:, 0] = np.where(c1 < c0, 1.0, -1.0)
    places = list(zip(label, (int(k) for k in place)))
    return dict(name=os.path.basename(os.path.dirname(os.path.abspath(parts_path))) + "/" + os.path.basename(parts_path), places=places, x=x, feats=feats, logp=logp, f=f, a=a, q=q, act=act, c0=c0, c1=c1, labs=labels(rows_path, places))


def fit(z, shift, x, logp, f, a):
    n = z.shape[1]
    th = np.zeros(n + 1)
    m, v = np.zeros_like(th), np.zeros_like(th)
    lr, b1, b2 = 0.05, 0.9, 0.999
    for step in range(1, 401):
        rho = 1 / (1 + np.exp(-np.clip(z @ th[:n] + th[n] + shift, -700, 700)))
        _, fp = sr.codes(rho, x, logp, f, a)
        gl = sr.grad_logit(rho, x, logp, f, fp, a)
        grad = np.concatenate([z.T @ gl / len(x) + 1e-3 * th[:n], [gl.mean()]])
        m, v = b1 * m + (1 - b1) * grad, b2 * v + (1 - b2) * grad * grad
        th -= lr * (m / (1 - b1**step)) / (np.sqrt(v / (1 - b2**step)) + 1e-8)
    return th


fits = [read(p) for p in opts["fit"].split(",")]
reads = [read(p) for p in opts["read"].split(",")]
if "parse" in flags:
    sys.exit(0)
cat = lambda k: np.concatenate([d[k] for d in fits])
tfe, tx, tlp, tf, tact, a = cat("feats"), cat("x"), cat("logp"), cat("f"), cat("act"), fits[0]["a"]
dw = fits[0]["q"].shape[1]
n = tfe.shape[1]
mu, sd = tfe.mean(axis=0), tfe.std(axis=0) + 1e-9
if "common" in flags:
    sd = np.concatenate([np.full(n - dw, np.sqrt((sd[:n - dw] ** 2).mean())), np.full(dw, np.sqrt((sd[n - dw:] ** 2).mean()))])
norm = lambda fe: (fe - mu) / sd
tz = norm(tfe)
zero = np.zeros(len(tx))
th_b = fit(tz, zero, tx, tlp, tf, a)
th_h = fit(tz[:, :n - dw], zero, tx, tlp, tf, a)
th_c = fit(tz, ln2 * tact, tx, tlp, tf, a) if "nosum" not in flags else None
sig = lambda v: 1 / (1 + np.exp(-np.clip(v, -700, 700)))
built = lambda d: 1 / (1 + np.exp2(-np.clip(d["q"] @ np.array(key[:dw], dtype=float) / 2.0**24 + key[dw] / 2.0**16 + d["act"], -1000, 1000)))


def integers(th, with_question, gain=0):
    """A fit as the engine's switch line: bits a unit of the raw read on 2^−24, the log-odds on 2^−16."""
    k = n if with_question else n - dw
    w = th[:k] / sd[:k] / ln2
    bias = (th[k] - (th[:k] * mu[:k] / sd[:k]).sum()) / ln2
    here_ = np.rint(w[:n - dw] * 2.0**24).astype(np.int64)
    quest = np.rint(w[n - dw:] * 2.0**24).astype(np.int64) if with_question else np.zeros(dw, dtype=np.int64)
    return list(quest) + [int(np.rint(bias * 2.0**16)), key[dw + 1]] + list(here_) + [gain]


def through(line, d):
    logit = (d["feats"][:, n - dw:] @ np.array(line[:dw], dtype=float) + d["feats"][:, :n - dw] @ np.array(line[dw + 2:-1], dtype=float)) / 2.0**24 + line[dw] / 2.0**16 + line[-1] / 2.0**16 * d["act"]
    return 1 / (1 + np.exp2(-np.clip(logit, -1000, 1000)))


lines = {}
if "out" in opts:
    lines = {"(i) law (b) through the file's integers": integers(th_b, True), "(j) law (h) through the file's integers": integers(th_h, False)}
    if th_c is not None:
        lines["(k) law (c) through the file's integers"] = integers(th_c, True, 65536)
    for (name, line), path in zip(lines.items(), (opts["out"], opts["out"] + ".h", opts["out"] + ".c")):
        open(path, "w").write(" ".join(str(int(v)) for v in line) + "\n")
        print(f"{name}: {len(line)} integers; slopes over her read at the place: largest {int(np.abs(line[dw + 2:-1]).max())}, over the question's read: largest {int(np.abs(line[:dw]).max())}; log-odds inside an act {line[dw] / 2.0**16:.2f} bits, outside {line[dw + 1] / 2.0**16:.2f}")

print(f"{'planted: ' if 'plant' in flags else ''}fit files {', '.join(d['name'] for d in fits)}: {len(set((d['name'], pl[0]) for d in fits for pl in d['places']))} rows, {len(tx)} places; her read {n - dw} coordinates, the question's {dw}; the key's log-odds inside an act as built {key[dw] / 2.0**16:.2f} bits")
short = lambda s: s.split(" ")[0] if s.startswith("(") else s.split(" ")[1][:6]
for d in reads + fits:
    z = norm(d["feats"])
    cz = lambda rho: sr.codes(rho, d["x"], d["logp"], d["f"], d["a"])[0]
    laws = collections.OrderedDict()
    laws["her face alone"] = (d["c0"], np.zeros(len(d["x"])))
    laws["the series open"] = (d["c1"], np.ones(len(d["x"])))
    laws["the better of the two"] = (np.minimum(d["c0"], d["c1"]), (d["c1"] < d["c0"]).astype(float))
    for name, rho in (("(a) as built", built(d)), ("(b) her read at the place and the question's", sig(z @ th_b[:n] + th_b[n])),
                      ("(h) her read at the place alone", sig(z[:, :n - dw] @ th_h[:n - dw] + th_h[n - dw])), ("(c) law (b) with the act's sum", None if th_c is None else sig(z @ th_c[:n] + th_c[n] + ln2 * d["act"]))):
        if rho is not None:
            laws[name] = (cz(rho), rho)
    for name, line in lines.items():
        rho = through(line, d)
        laws[name] = (cz(rho), rho)
    kind = "the fit's own rows" if d in fits else "read rows"
    print(f"\n{d['name']} ({kind}): {len(d['x'])} places")
    print(f"{'law':46s} bits a place   switch mean   0.8 or more")
    for name, (c, rho) in laws.items():
        print(f"{name:46s}   {c.mean():7.3f}       {rho.mean():6.3f}       {(rho >= 0.8).mean():6.3f}")
    labs = [l[0] for l in d["labs"]]
    sw = list(laws)[3:]
    print(f"\n{'place':78s} places " + " ".join(f"{short(s):>7s}" for s in laws) + "   | the switch's mean, then the share at 0.8 or more: " + " ".join(short(s) for s in sw))
    for lab in sorted(set(labs)):
        idx = np.array([l == lab for l in labs])
        print(f"{lab[:78]:78s} {int(idx.sum()):5d}  " + " ".join(f"{laws[s][0][idx].mean():7.3f}" for s in laws) + "   |  " + " ".join(f"{laws[s][1][idx].mean():5.2f}" for s in sw) + "   " + " ".join(f"{(laws[s][1][idx] >= 0.8).mean():5.2f}" for s in sw))
    tops = {}
    for name, (c, rho) in laws.items():
        fp = (1 - rho)[:, None] / d["a"] + rho[:, None] * d["f"]
        tops[name] = (d["logp"] + np.log2(fp)).argmax(axis=1) == d["x"]
    asks = collections.defaultdict(list)
    lines_of = collections.defaultdict(list)
    rows_of = collections.defaultdict(list)
    for i, (lab, what, name, radix, extra) in enumerate(d["labs"]):
        if what == "ask":
            asks[(radix, extra, name)].append(i)
        elif what == "row":
            rows_of[(radix, name)].append(i)
        elif d["places"][i][1] > 0:  # place 0 of a chain is the line feed that ends the question's own line
            lines_of[(radix, name, extra[:d["places"][i][1]].count("\n"))].append(i)
    if rows_of:
        kinds = sorted(set(k[0] for k in rows_of))
        print(f"\n{'kind of row':30s} {'rows':>5s} | bits a row: " + " ".join(f"{short(s_):>7s}" for s_ in laws) + " | rows whole by the top: " + " ".join(f"{short(s_):>6s}" for s_ in laws))
        for kd in kinds + ["all"]:
            mine = [np.array(idx) for (k0, _), idx in rows_of.items() if kd in (k0, "all")]
            print(f"{kd[:30]:30s} {len(mine):5d} |             " + " ".join(f"{sum(laws[s_][0][idx].sum() for idx in mine) / len(mine):7.3f}" for s_ in laws) + " |                        " + " ".join(f"{sum(1 for idx in mine if tops[s_][idx].all()):6d}" for s_ in laws))
    if asks:
        groups = sorted(set(k[:2] for k in asks))
        print("\na ruler: asks whose every place has the written symbol as the joined face's top")
        print(f"{'law':46s} " + " ".join(f"{g[0][:9] + ', ' + g[1][:8] + ' /' + str(sum(1 for k in asks if k[:2] == g)):>30s}" for g in groups))
        for name in laws:
            print(f"{name:46s} " + " ".join(f"{sum(1 for k, idx in asks.items() if k[:2] == g and tops[name][idx].all()):30d}" for g in groups))
    if lines_of:
        def kind_of(line):
            if " = " in line:
                return "a product record" if " * " in line else "a sum record"
            return "a state line" if " * " in line else "the answer line"
        text = {name: extra for lab, what, name, radix, extra in d["labs"] if what == "chain"}
        kinds = ["a state line", "a product record", "a sum record", "the answer line"]
        for radix in sorted(set(k[0] for k in lines_of)):
            mine = {k: v for k, v in lines_of.items() if k[0] == radix}
            total = collections.Counter(kind_of(text[nm].split("\n")[l]) for _, nm, l in mine)
            names = sorted(set(nm for _, nm, _ in mine))
            print(f"\na ruler, {radix}: lines, by kind, whose every place has the written symbol as the joined face's top")
            print(f"{'law':46s} " + " ".join(f"{k + ' /' + str(total[k]):>22s}" for k in kinds) + f" {'chains /' + str(len(names)):>12s}")
            for name in laws:
                whole, broken = collections.Counter(), set()
                for (_, nm, l), idx in mine.items():
                    if tops[name][idx].all():
                        whole[kind_of(text[nm].split("\n")[l])] += 1
                    else:
                        broken.add(nm)
                print(f"{name:46s} " + " ".join(f"{whole[k]:22d}" for k in kinds) + f" {len(names) - len(broken):12d}")
