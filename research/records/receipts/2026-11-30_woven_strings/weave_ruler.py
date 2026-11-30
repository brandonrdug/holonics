"""What the second face would put at each place of held speech, one string or woven, before any write runs. A ruler on the host.

python3 -I weave_ruler.py ROWS OWN_DIR DIR [DIR ...]
ROWS is read-reach's table (the four voices' 1,000-sample prompts and the held speech's first 1,199 samples); each DIR a read-reach
`heard:T:H` output (heard.tsv: row, place, written class, sharpness, the row's sources site:class:share on 2^-63, her logits, ...), OWN_DIR
the block's own string. At every place from 1,000 on, teacher-forced (the held past, never her writes):
  p   her own face, 2^(z / 2^16) over her logits (the field's exponential at temperature one), normalized;
  s_k each string's shares by symbol;
  joint(w) the woven product, prop. to prod_k max(s_k, 2^-16)^(w_k) (crate::field::heard::woven_joint);
  q   the second face at its founding gate (one half, the two receivers' equal budget): q = (1 - g*held) p + g s, held = sum s.
Read per voice, over places whose past has a clear period (comb.py's rule, strength 0.5 or more), as comb.py reads them:
  bits   -log2 q(next held sample), the cost of the held speech under q;
  atP    q's share at the level the voice held one period back;
  jump   q's share on levels three or more from the sample before (static: a draw that leaves the voice's own step);
  far    q's share on symbols that are no level of the codec's 13 (a draw that leaves the sound).
Configurations: her face alone (the control); p259's arm (the own string, unfloored, as the second face read it); the woven
product founded on the own string (grip one, the rest zero: the arm's founding); the strings at equal grips one; and grips located from
the tension (the code's own descent over the even places, read on the odd: the founding law's located operands, never a dial set by hand).
"""
import sys
import numpy as np

OCT = [0xC0, 0xC1] + list(range(0xF5, 0x100))
LEVEL = {o: i for i, o in enumerate(OCT)}
FLOOR = 2.0 ** -16

def load_rows(path):
    rows = []
    for line in open(path):
        label, known, nxt = line.rstrip("\n").split("\t")
        b = bytes.fromhex(known[4:]) + bytes.fromhex(nxt[4:])
        rows.append((label, b))
    return rows

def period(x, t):
    w = x[t - 640:t] - x[t - 640:t].mean()
    d = float((w * w).sum())
    if d == 0:
        return 0, 0.0
    r = [float((w[l:] * w[:-l]).sum()) / d * len(w) / (len(w) - l) for l in range(40, 321)]
    top = max(r)
    for k in range(1, len(r) - 1):
        if r[k] >= 0.9 * top and r[k] >= r[k - 1] and r[k] >= r[k + 1]:
            return 40 + k, r[k]
    k = int(np.argmax(r))
    return 40 + k, r[k]

def load_heard(d, alphabet=None):
    out = {}
    for line in open(d + "/heard.tsv"):
        f = line.rstrip("\n").split("\t")
        r, t, x = int(f[0]), int(f[1]), int(f[2])
        if t < 1000:
            continue
        logits = np.array([int(v) for v in f[5].split(" ")], np.float64)
        s = np.zeros(len(logits))
        for src in f[4].split(" "):
            if src:
                _, c, p = src.split(":")
                c = int(c)
                if c < len(s):
                    s[c] += int(p) / 2.0 ** 63
        out[(r, t)] = (x, logits, s)
    return out

def face(logits):
    z = (logits - logits.max()) / 65536.0
    m = np.exp2(z)
    return m / m.sum()

def woven(ss, w):
    L = sum(wk * np.log2(np.maximum(s, FLOOR)) for s, wk in zip(ss, w))
    m = np.exp2(L - L.max())
    return m / m.sum()

def second(p, s, g=0.5):
    held = s.sum()
    return (1 - g * held) * p + g * s

rows = load_rows(sys.argv[1])
dirs = sys.argv[2:]
reads = [load_heard(d) for d in dirs]
names = [d.rstrip("/").split("/")[-1] for d in dirs]
# the class of each octet: the codec's classes are read from the heard rows (a place's written class against the octet held there)
cls_of = {}
for (r, t), (x, _, _) in reads[0].items():
    cls_of.setdefault(rows[r][1][t], x)
oct_of = {c: o for o, c in cls_of.items()}
level_of_class = {c: LEVEL[o] for c, o in oct_of.items() if o in LEVEL}

places = []
for (r, t) in sorted(reads[0]):
    if not all((r, t) in rd for rd in reads):
        continue
    label, b = rows[r]
    x = np.array([LEVEL.get(o, 6) for o in b], np.float64)
    P, strength = period(x, t)
    if P == 0 or strength < 0.5:
        continue
    places.append((r, t, P))

def read(q_of, subset=None):
    acc = {}
    for i, (r, t, P) in enumerate(places):
        if subset is not None and i % 2 != subset:
            continue
        label, b = rows[r]
        xt, logits, _ = reads[0][(r, t)]
        q = q_of(r, t)
        prev = LEVEL.get(b[t - 1], 6)
        back = cls_of.get(b[t - P])
        lev = np.full(len(q), -99.0)
        for c, l in level_of_class.items():
            if c < len(q):
                lev[c] = l
        a = acc.setdefault(label, [])
        a.append((-np.log2(max(q[xt], 1e-30)), q[back] if back is not None and back < len(q) else 0.0,
                  q[(lev >= 0) & (np.abs(lev - prev) >= 3)].sum(), q[lev < 0].sum()))
    return {k: np.array(v).mean(0) for k, v in acc.items()}

def show(name, res):
    for label in sorted(res):
        m = res[label]
        print(f"{name:28s} {label:8s} places={sum(1 for r, t, P in places if rows[r][0] == label):4d} bits={m[0]:.3f} atP={m[1]:.3f} jump={m[2]:.3f} far={m[3]:.3f}")

own = 0
def p_of(r, t):
    return face(reads[0][(r, t)][1])
def strings_at(r, t):
    return [rd[(r, t)][2] for rd in reads]

# the held speech's own step: how often the next sample is three or more levels from the one before
held_jump = {}
for (r, t, P) in places:
    b = rows[r][1]
    held_jump.setdefault(rows[r][0], []).append(abs(LEVEL.get(b[t], 6) - LEVEL.get(b[t - 1], 6)) >= 3)
print("held speech: share of steps of three levels or more " + " ".join(f"{k}={np.mean(v):.3f}" for k, v in sorted(held_jump.items())))
print("strings: " + " ".join(f"{i}={n}" for i, n in enumerate(names)))
show("control (her face)", read(lambda r, t: p_of(r, t)))
show("p259 (own string, unfloored)", read(lambda r, t: second(p_of(r, t), strings_at(r, t)[own])))
w0 = np.zeros(len(reads)); w0[own] = 1
show("woven founded (own grip 1)", read(lambda r, t: second(p_of(r, t), woven(strings_at(r, t), w0))))
w1 = np.ones(len(reads))
show("woven equal grips 1", read(lambda r, t: second(p_of(r, t), woven(strings_at(r, t), w1))))
show("woven equal grips 1/K", read(lambda r, t: second(p_of(r, t), woven(strings_at(r, t), w1 / len(reads)))))
# grips and the gate located from the tension: descend the even places' code in the grips (the woven return's grip covector) at each of
# a few gates, keep the gate whose even places cost least, read on the odd places
ev = [(r, t) for i, (r, t, P) in enumerate(places) if i % 2 == 0]
S = np.array([[np.log2(np.maximum(s, FLOOR)) for s in strings_at(r, t)] for r, t in ev])   # [n][K][A]
Pf = np.array([p_of(r, t) for r, t in ev])
X = np.array([reads[0][(r, t)][0] for r, t in ev])
idx = np.arange(len(X))
def fit(g, w):
    w = w.copy()
    for it in range(300):
        L = np.einsum("k,nka->na", w, S)
        m = np.exp2(L - L.max(1, keepdims=True)); j = m / m.sum(1, keepdims=True)
        q = (1 - g) * Pf + g * j
        qx = q[idx, X]
        jx = j[idx, X]
        Sx = S[idx, :, X]
        Sm = np.einsum("na,nka->nk", j, S)
        grad = -(g / qx)[:, None] * np.log(2) * jx[:, None] * (Sx - Sm) / np.log(2)
        gm = grad.mean(0)
        w = np.maximum(w - 0.05 * gm / max(1e-12, np.abs(gm).max()) * (0.5 + 0.5 * (1 - it / 300)), 0)
    L = np.einsum("k,nka->na", w, S)
    m = np.exp2(L - L.max(1, keepdims=True)); j = m / m.sum(1, keepdims=True)
    q = (1 - g) * Pf + g * j
    return w, float(-np.log2(q[idx, X]).mean())
best = None
for g in (1 / 64, 1 / 16, 1 / 8, 1 / 4, 1 / 2):
    w, bits = fit(g, w0 if best is None else best[1])
    print(f"gate {g:.4f}: even places {bits:.4f} bits, grips " + " ".join(f"{n}={v:.2f}" for n, v in zip(names, w)))
    if best is None or bits < best[2]:
        best = (g, w, bits)
g, w, _ = best
print(f"located: gate {g:.4f}, grips " + " ".join(f"{n}={v:.2f}" for n, v in zip(names, w)) + f"; her face alone on the even places {float(-np.log2(Pf[idx, X]).mean()):.4f} bits")
show("woven located (odd places)", read(lambda r, t: second(p_of(r, t), woven(strings_at(r, t), w), g), subset=1))
show("control (odd places)", read(lambda r, t: p_of(r, t), subset=1))
