#!/usr/bin/env python3
"""Weight-only culture of one small open model (SmolLM2-135M): contractions of its tensors, no sequence run, no
nonlinearity applied, no output of the model computed. Record of December 6 (tensors as data).

Reads, from the safetensors file, only the token embedding (tied with the unembedding) and each layer's query and key maps,
fetched by byte range (fetch.py beside this file), and the tokenizer's vocabulary as byte strings.

M1  spelling: how much of each token's embedding is a byte code (a sum over its bytes on coprime clocks, the code that closes
    every tokenization cycle), fitted on half the vocabulary and scored on the other half; a shuffled control.
M2  token families as character orbits: the discrete Fourier power of the digits, months and weekdays.
M3  meaning: the remainder after spelling, its spectrum and the nearest neighbours of a few words in each part.
M4  heads as clocks: each head's rotation-averaged query-key power by rotary band, binned by the band's period in places.
Run: python3 culture.py /tmp/smol   (under a minute on four cores; floats are the ruler's)."""
import json, sys, math
import numpy as np

D = sys.argv[1] if len(sys.argv) > 1 else "/tmp/smol"
out = []
def say(*a):
    s = " ".join(str(x) for x in a); out.append(s); print(s, flush=True)

def bf16(name, shape):
    u = np.fromfile(f"{D}/{name}.bin", dtype=np.uint16).astype(np.uint32) << 16
    return u.view(np.float32).reshape(shape)

cfg = json.load(open(f"{D}/config.json"))
V, d = cfg["vocab_size"], cfg["hidden_size"]
E = bf16("embed_tokens", (V, d)).astype(np.float64)

# the vocabulary as byte strings (byte-level BPE's printable chart of bytes, inverted)
def bytes_to_unicode():
    bs = list(range(ord("!"), ord("~") + 1)) + list(range(ord("¡"), ord("¬") + 1)) + list(range(ord("®"), ord("ÿ") + 1))
    cs = bs[:]; n = 0
    for b in range(256):
        if b not in bs: bs.append(b); cs.append(256 + n); n += 1
    return dict(zip(bs, [chr(c) for c in cs]))
u2b = {c: b for b, c in bytes_to_unicode().items()}
tok = json.load(open(f"{D}/tokenizer.json"))
special = {a["id"] for a in tok.get("added_tokens", [])}
word = {}
for s, i in tok["model"]["vocab"].items():
    if i in special or i >= V: continue
    try: word[i] = bytes(u2b[c] for c in s)
    except KeyError: pass
ids = np.array(sorted(word)); W = [word[i] for i in ids]
say(f"model SmolLM2-135M: vocabulary {V}, width {d}; {len(ids)} tokens read as byte words ({len(special)} special left out)")
X0 = E[ids]; mu = X0.mean(0); Y = X0 - mu

# M1: byte code on coprime clocks (period 1 = the bag of bytes)
periods = [1, 2, 3, 5, 7, 11, 13]
cols = []
for p in periods:
    cols.append(("c", p))
    if p > 2: cols.append(("s", p))
F = 256 * len(cols)
def design(words):
    X = np.zeros((len(words), F), dtype=np.float32)
    for r, w in enumerate(words):
        for i, b in enumerate(w):
            for c, (kind, p) in enumerate(cols):
                ang = 2 * math.pi * i / p
                X[r, 256 * c + b] += math.cos(ang) if kind == "c" else math.sin(ang)
    return X
def positional(words, L=8, S=4):
    X = np.zeros((len(words), 256 * (L + 1 + S)), dtype=np.float32)
    for r, w in enumerate(words):
        for i, b in enumerate(w):
            X[r, 256 * min(i, L) + b] += 1
        for j, b in enumerate(reversed(w[-S:])):
            X[r, 256 * (L + 1 + j) + b] += 1
    return X
rng = np.random.default_rng(1206)
perm = rng.permutation(len(ids)); tr, te = perm[: len(ids) // 2], perm[len(ids) // 2:]
def fit_score(X, Y, tr, te, lam=1e-2):
    A = X[tr].astype(np.float64); G = A.T @ A
    G[np.diag_indices_from(G)] += lam * np.trace(G) / G.shape[0] + 1e-9
    Wt = np.linalg.solve(G, A.T @ Y[tr])
    R = Y[te] - X[te].astype(np.float64) @ Wt
    return 1 - (R ** 2).sum() / (Y[te] ** 2).sum(), Wt
Xh = design(W)
r2h, Wh = fit_score(Xh, Y, tr, te)
Xp = positional(W)
r2p, _ = fit_score(Xp, Y, tr, te)
Ysh = Y[rng.permutation(len(ids))]
r2s, _ = fit_score(Xh, Ysh, tr, te)
say(f"M1 spelling, held-out half: byte code on clocks {periods} ({F} columns) explains {r2h:.3f} of the embedding's energy;")
say(f"   the free positional byte tables (left 8 places, tail, last 4) explain {r2p:.3f}; the shuffled control {r2s:.3f}")
lens = np.array([len(w) for w in W])
Rfull = Y - Xh.astype(np.float64) @ fit_score(Xh, Y, np.arange(len(ids)), te)[1]
for lo, hi in [(1, 1), (2, 3), (4, 6), (7, 99)]:
    m = (lens >= lo) & (lens <= hi)
    sh = 1 - (Rfull[m] ** 2).sum() / (Y[m] ** 2).sum()
    say(f"   tokens of {lo}-{hi} bytes: {m.sum():6d}, spelling share (fit on all) {sh:.3f}")

# M3: meaning = the remainder; its spectrum and neighbours
ev = np.linalg.eigvalsh(Rfull.T @ Rfull)[::-1]; ev = ev / ev.sum()
cum = np.cumsum(ev)
say(f"M3 meaning remainder: {(Rfull**2).sum()/(Y**2).sum():.3f} of the energy; components for half of it {int(np.searchsorted(cum, .5))+1},"
    f" for 90% {int(np.searchsorted(cum, .9))+1} of {d}; participation ratio {1/(ev**2).sum():.0f}")
index = {w: k for k, w in enumerate(W)}
Spell = Y - Rfull
def nn(M, w, k=5):
    if w not in index: return None
    v = M[index[w]]; n = np.linalg.norm(M, axis=1) * np.linalg.norm(v) + 1e-12
    s = (M @ v) / n; s[index[w]] = -9
    return [W[j].decode("utf-8", "replace") for j in np.argsort(-s)[:k]]
for probe in [b" king", b" Paris", b" running", b" seven", b" blue"]:
    a, b = nn(Rfull, probe), nn(Spell, probe)
    if a: say(f"   {probe.decode()!r:11s} meaning: {a} | spelling: {b}")

# M2: families as character orbits
def family(words, M, name):
    if not all(w in index for w in words): say(f"M2 {name}: not all single tokens"); return
    Z = M[[index[w] for w in words]]; Z = Z - Z.mean(0)
    n = len(words); Fz = np.fft.fft(Z, axis=0); P = (np.abs(Fz) ** 2).sum(1)[1: n // 2 + 1]
    P = P / P.sum()
    say(f"M2 {name} (n={n}): power by harmonic k=1..{n//2} (period n/k): " + ", ".join(f"{k}:{p:.2f}" for k, p in enumerate(P, 1)))
family([str(k).encode() for k in range(10)], Y, "digits 0-9, raw embedding")
months = ["January","February","March","April","May","June","July","August","September","October","November","December"]
days = ["Monday","Tuesday","Wednesday","Thursday","Friday","Saturday","Sunday"]
family([(" " + m).encode() for m in months], Y, "months, raw")
family([(" " + m).encode() for m in months], Rfull, "months, meaning")
family([(" " + m).encode() for m in days], Y, "weekdays, raw")
family([(" " + m).encode() for m in days], Rfull, "weekdays, meaning")

# M4: heads as clocks
H, KV, dh, base = cfg["num_attention_heads"], cfg["num_key_value_heads"], d // cfg["num_attention_heads"], cfg["rope_theta"]
theta = base ** (-2 * np.arange(dh // 2) / dh); per = 2 * math.pi / theta
bins = [(0, 16), (16, 256), (256, 8192), (8192, 1e12)]
say(f"M4 heads as clocks: {H} heads, {KV} key heads, {dh} wide, rotary base {base}; band periods {per[0]:.1f} to {per[-1]:.0f} places;"
    " rotation-averaged query-key power by band period (places):")
say("   layer  " + "  ".join(f"{int(a)}-{int(b) if b < 1e11 else 'inf'}" for a, b in bins))
allp = np.zeros(len(bins))
for l in range(cfg["num_hidden_layers"]):
    q = bf16(f"layers.{l}.self_attn.q_proj", (H, dh, d)).astype(np.float64)
    k = bf16(f"layers.{l}.self_attn.k_proj", (KV, dh, d)).astype(np.float64)
    pw = np.zeros(dh // 2)
    for h in range(H):
        g = h // (H // KV)
        for j in range(dh // 2):
            a = (q[h, j] ** 2).sum() + (q[h, j + dh // 2] ** 2).sum()
            b = (k[g, j] ** 2).sum() + (k[g, j + dh // 2] ** 2).sum()
            pw[j] += a * b / 2
    pb = np.array([pw[(per >= lo) & (per < hi)].sum() for lo, hi in bins]); pb /= pb.sum(); allp += pb
    if l in (0, 1, 2, 5, 10, 15, 20, 25, 29): say(f"   {l:5d}  " + "  ".join(f"{x:.2f}" for x in pb))
allp /= allp.sum()
say("   all    " + "  ".join(f"{x:.2f}" for x in allp))
open(__file__.replace("culture.py", "culture_output.txt"), "w").write("\n".join(out) + "\n")
