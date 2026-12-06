#!/usr/bin/env python3
"""Do two brands' lexicons agree on the byte words they share? Weight-only: two token embeddings (SmolLM2-135M, 576 wide,
and Qwen2.5-0.5B, 896 wide, different tokenizers and training), no sequence run, no nonlinearity applied.

Over the byte words that are single tokens in both vocabularies: linear CKA of the raw embeddings and of the meaning
remainders (each model's byte code on coprime clocks removed, fitted on the shared words), with a shuffled control; the
overlap of ten nearest neighbours; and a linear chart from one model's meaning to the other's fitted on half the shared words
and scored on the other half. Record of December 6 (tensors as data).
Run: python3 crossbrand.py /tmp/smol /tmp/qwen  (about two minutes; floats are the ruler's)."""
import json, sys, math
import numpy as np

A_dir, B_dir = (sys.argv[1], sys.argv[2]) if len(sys.argv) > 2 else ("/tmp/smol", "/tmp/qwen")
out = []
def say(*a):
    s = " ".join(str(x) for x in a); out.append(s); print(s, flush=True)
def bytes_to_unicode():
    bs = list(range(ord("!"), ord("~") + 1)) + list(range(ord("¡"), ord("¬") + 1)) + list(range(ord("®"), ord("ÿ") + 1))
    cs = bs[:]; n = 0
    for b in range(256):
        if b not in bs: bs.append(b); cs.append(256 + n); n += 1
    return dict(zip(bs, [chr(c) for c in cs]))
u2b = {c: b for b, c in bytes_to_unicode().items()}
def load(D):
    cfg = json.load(open(f"{D}/config.json")); V, d = cfg["vocab_size"], cfg["hidden_size"]
    u = np.fromfile(f"{D}/embed_tokens.bin", dtype=np.uint16).astype(np.uint32) << 16
    E = u.view(np.float32).reshape(V, d)
    tok = json.load(open(f"{D}/tokenizer.json")); special = {a["id"] for a in tok.get("added_tokens", [])}
    word = {}
    for s, i in tok["model"]["vocab"].items():
        if i in special or i >= V: continue
        try: word[bytes(u2b[c] for c in s)] = i
        except KeyError: pass
    return E, word, d
EA, wA, dA = load(A_dir); EB, wB, dB = load(B_dir)
shared = sorted(set(wA) & set(wB))
say(f"SmolLM2-135M {len(wA)} byte words, Qwen2.5-0.5B {len(wB)}; shared single-token byte words: {len(shared)}")
XA = EA[[wA[w] for w in shared]].astype(np.float64); XB = EB[[wB[w] for w in shared]].astype(np.float64)
XA -= XA.mean(0); XB -= XB.mean(0)

periods = [1, 2, 3, 5, 7, 11, 13]; cols = []
for p in periods:
    cols.append(("c", p))
    if p > 2: cols.append(("s", p))
F = 256 * len(cols)
S = np.zeros((len(shared), F), dtype=np.float32)
for r, w in enumerate(shared):
    for i, b in enumerate(w):
        for c, (kind, p) in enumerate(cols):
            ang = 2 * math.pi * i / p
            S[r, 256 * c + b] += math.cos(ang) if kind == "c" else math.sin(ang)
S64 = S.astype(np.float64); G = S64.T @ S64; G[np.diag_indices_from(G)] += 1e-2 * np.trace(G) / F
def remainder(X): return X - S64 @ np.linalg.solve(G, S64.T @ X)
MA, MB = remainder(XA), remainder(XB)
def cka(X, Y):
    return (np.linalg.norm(Y.T @ X) ** 2) / (np.linalg.norm(X.T @ X) * np.linalg.norm(Y.T @ Y))
rng = np.random.default_rng(1206); sh = rng.permutation(len(shared))
say(f"linear CKA, raw embeddings: {cka(XA, XB):.3f} (shuffled {cka(XA, XB[sh]):.3f}); meaning remainders: {cka(MA, MB):.3f} (shuffled {cka(MA, MB[sh]):.3f})")
sA = 1 - (MA ** 2).sum() / (XA ** 2).sum(); sB = 1 - (MB ** 2).sum() / (XB ** 2).sum()
say(f"spelling share on the shared words: SmolLM2 {sA:.3f}, Qwen {sB:.3f}")
def unit(M): return M / (np.linalg.norm(M, axis=1, keepdims=True) + 1e-12)
UA, UB = unit(MA), unit(MB)
probe = rng.choice(len(shared), 2000, replace=False)
def topk(U, i, k=10):
    s = U @ U[i]; s[i] = -9; return set(np.argpartition(-s, k)[:k])
ov = np.mean([len(topk(UA, i) & topk(UB, i)) / 10 for i in probe])
ovs = np.mean([len(topk(UA, i) & topk(UB[sh], i)) / 10 for i in probe[:300]])
say(f"ten nearest neighbours in meaning shared between the two brands: {ov:.3f} (shuffled {ovs:.3f}; chance {10/len(shared):.4f})")
half = rng.permutation(len(shared)); tr, te = half[: len(shared) // 2], half[len(shared) // 2:]
def chart(X, Y):
    Gx = X[tr].T @ X[tr]; Gx[np.diag_indices_from(Gx)] += 1e-3 * np.trace(Gx) / Gx.shape[0]
    T = np.linalg.solve(Gx, X[tr].T @ Y[tr]); R = Y[te] - X[te] @ T
    return 1 - (R ** 2).sum() / ((Y[te] - Y[tr].mean(0)) ** 2).sum()
say(f"linear chart between the meanings, held-out half: SmolLM2 to Qwen explains {chart(MA, MB):.3f}, Qwen to SmolLM2 {chart(MB, MA):.3f}")
names = [b" king", b" Paris", b" seven", b" blue", b" running", b" because"]
for w in names:
    if w in shared:
        i = shared.index(w)
        a = [shared[j].decode("utf-8", "replace") for j in sorted(topk(UA, i, 6), key=lambda j: -UA[j] @ UA[i])]
        b = [shared[j].decode("utf-8", "replace") for j in sorted(topk(UB, i, 6), key=lambda j: -UB[j] @ UB[i])]
        say(f"   {w.decode()!r:11s} SmolLM2: {a} | Qwen: {b}")
open(__file__.replace("crossbrand.py", "crossbrand_output.txt"), "w").write("\n".join(out) + "\n")
