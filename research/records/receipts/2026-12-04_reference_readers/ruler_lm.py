#!/usr/bin/env python3
"""A ruler, not a part of the machine (the lead, December 4): a byte-level reference reader of her size, trained on the store's own
training slices at their shares, and read on the same held rows her strand read codes (store600: each row's places after its first,
the row's own prefix as context). It measures where her size stands on this text and which structural feature of a reader buys the
level: full reach against her near field's, depth with its own charts against one chart iterated, a per-place nonlinearity against none.
usage: ruler_lm.py TAG [--layers L] [--d D] [--heads H] [--window W] [--tied] [--no-mlp] [--steps S] [--batch B] [--ctx C] [--lr LR]"""
import argparse, math, os, time
import numpy as np
import torch, torch.nn as nn, torch.nn.functional as F

p = argparse.ArgumentParser()
p.add_argument("tag"); p.add_argument("--layers", type=int, default=4); p.add_argument("--d", type=int, default=192)
p.add_argument("--heads", type=int, default=4); p.add_argument("--window", type=int, default=0); p.add_argument("--tied", action="store_true")
p.add_argument("--no-mlp", action="store_true"); p.add_argument("--steps", type=int, default=8000); p.add_argument("--batch", type=int, default=64)
p.add_argument("--ctx", type=int, default=256); p.add_argument("--lr", type=float, default=2e-3); p.add_argument("--seed", type=int, default=1)
p.add_argument("--eval-every", type=int, default=1000); p.add_argument("--diet", action="store_true"); p.add_argument("--ffn", default="mlp"); p.add_argument("--dump", default=""); p.add_argument("--seq", action="store_true"); p.add_argument("--const-lr", action="store_true"); p.add_argument("--docs", type=int, default=0)
a = p.parse_args()
torch.manual_seed(a.seed); rng = np.random.default_rng(a.seed); dev = "cuda"
ST = os.environ.get("HOLONICS", ".") + "/.local/corpus/store-2026-12-03-wide-wave-raster-marked"
SHARES = {"code": 40, "web": 20, "science": 20, "books": 12, "wikidata": 8}
if a.diet: SHARES = {"code": 30.6, "web": 15.2, "science": 14.5, "books": 8.9, "wikidata": 5.8, "theory": 11.2, "logic": 16.6}
bins = {s: np.memmap(f"{ST}/DOCS_{s}.bin", dtype=np.uint8, mode="r") for s in SHARES}
names = list(SHARES); probs = np.array([SHARES[s] for s in names], dtype=np.float64); probs /= probs.sum()

cursor = {s: 0 for s in SHARES}
# Her pass's regime (--docs N): each slice reads N current documents, each from its start to its end in windows, a finished one replaced by
# a document drawn anywhere in the slice (her golden walk over pieces); a step's windows of one slice come from those documents in turn.
docs = {}
if a.docs:
    for sname in SHARES:
        ln = [l.split("\t") for l in open(f"{ST}/DOCS_{sname}.tsv").read().splitlines()[1:]]
        sz = np.array([int(w[1]) + int(w[2]) for w in ln], dtype=np.int64); off = np.concatenate([[0], np.cumsum(sz)[:-1]])
        keep = sz > a.ctx + 1; docs[sname] = (off[keep], sz[keep], [None] * a.docs, 0)
def doc_window(sname):
    off, sz, cur, turn = docs[sname]; j = turn % a.docs
    if cur[j] is None or cur[j][1] + a.ctx + 1 > cur[j][2]:
        k = rng.integers(0, len(off)); cur[j] = [off[k], 0, sz[k]]
    o = cur[j][0] + cur[j][1]; cur[j][1] += a.ctx + 1; docs[sname] = (off, sz, cur, turn + 1); return o
def batch():
    sl = rng.choice(len(names), size=a.batch, p=probs); out = np.empty((a.batch, a.ctx + 1), dtype=np.int64)
    for i, k in enumerate(sl):
        b = bins[names[k]]
        if a.docs:
            o = doc_window(names[k])
        elif a.seq:  # each slice read once, in order, as her pass reads its pieces
            o = cursor[names[k]]; cursor[names[k]] = o + a.ctx + 1
        else:
            o = rng.integers(0, len(b) - a.ctx - 1)
        out[i] = b[o:o + a.ctx + 1]
    t = torch.from_numpy(out).to(dev, non_blocking=True); return t[:, :-1], t[:, 1:]

rows = []
for line in open(os.environ.get("HOLONICS", ".") + "/.local/wt/lead/.local/run/tens/store600.tsv"):
    w = line.rstrip("\n").split("\t"); rows.append((w[0].split(":")[1], (w[1] + w[2]).replace("\\n", "\n").encode("utf-8")))

class Block(nn.Module):
    def __init__(s):
        super().__init__(); s.l1 = nn.LayerNorm(a.d); s.qkv = nn.Linear(a.d, 3 * a.d); s.o = nn.Linear(a.d, a.d)
        s.mlp = None if a.no_mlp or a.ffn != "mlp" else nn.Sequential(nn.LayerNorm(a.d), nn.Linear(a.d, 4 * a.d), nn.GELU(), nn.Linear(4 * a.d, a.d))
        # The per-place forms a lock can take, each at the MLP's count of entries (8 d^2 a layer): legs read the place's own state.
        legs = {"lock": 2, "pair": 2, "triad": 3, "triad0": 3}.get(a.ffn, 0)
        if legs:
            s.h = (8 * a.d) // (legs + 1); s.l2 = nn.LayerNorm(a.d); s.legs = nn.Linear(a.d, legs * s.h); s.ret = nn.Linear(s.h, a.d)
    def forward(s, x, mask):
        B, T, _ = x.shape; q, k, v = s.qkv(s.l1(x)).split(a.d, -1)
        q, k, v = (t.view(B, T, a.heads, -1).transpose(1, 2) for t in (q, k, v))
        y = F.scaled_dot_product_attention(q, k, v, attn_mask=mask[:T, :T])
        x = x + s.o(y.transpose(1, 2).reshape(B, T, a.d))
        if s.mlp is not None: return x + s.mlp(x)
        if a.ffn in ("lock", "pair", "triad", "triad0"):
            g = s.legs(s.l2(x)).split(s.h, -1)
            if a.ffn == "lock": c = g[0] * F.relu(g[1])
            elif a.ffn == "pair": c = g[0] * g[1]
            elif a.ffn == "triad": c = g[0] * g[1] * F.relu(g[2])
            else: c = g[0] * g[1] * g[2]
            return x + s.ret(c)
        return x

class LM(nn.Module):
    def __init__(s):
        super().__init__(); s.emb = nn.Embedding(256, a.d); s.pos = nn.Embedding(a.ctx, a.d)
        s.blocks = nn.ModuleList([Block() for _ in range(1 if a.tied else a.layers)]); s.ln = nn.LayerNorm(a.d)
        i = torch.arange(a.ctx); m = (i[None, :] <= i[:, None])
        if a.window: m &= (i[:, None] - i[None, :]) < a.window
        s.register_buffer("mask", m)
        nn.init.normal_(s.emb.weight, std=0.02); nn.init.normal_(s.pos.weight, std=0.02)
    def forward(s, x):
        h = s.emb(x) + s.pos(torch.arange(x.shape[1], device=x.device))
        for l in range(a.layers):
            h = s.blocks[0 if a.tied else l](h, s.mask)
        return s.ln(h) @ s.emb.weight.T

m = LM().to(dev); n_par = sum(t.numel() for t in m.parameters())
opt = torch.optim.AdamW(m.parameters(), lr=a.lr, betas=(0.9, 0.95), weight_decay=0.1)
def lr_at(t): return a.lr * min(1.0, (t + 1) / 200) * (1.0 if a.const_lr else (0.1 + 0.9 * 0.5 * (1 + math.cos(math.pi * min(1.0, t / a.steps)))))

@torch.no_grad()
def held(dump=None):
    m.eval(); s, n = {}, {}
    for i in range(0, len(rows), 64):
        chunk = rows[i:i + 64]; T = max(len(r[1]) for r in chunk)
        x = torch.zeros((len(chunk), T), dtype=torch.long); msk = torch.zeros((len(chunk), T - 1), dtype=torch.bool)
        for j, (_, b) in enumerate(chunk):
            x[j, :len(b)] = torch.tensor(list(b)); msk[j, :len(b) - 1] = True
        x, msk = x.to(dev), msk.to(dev)
        with torch.autocast("cuda", dtype=torch.bfloat16):
            lg = m(x[:, :-1]).float()
        nll = F.cross_entropy(lg.reshape(-1, 256), x[:, 1:].reshape(-1), reduction="none").view(len(chunk), -1)
        for j, (sl, b) in enumerate(chunk):
            v = nll[j][msk[j]]; s[sl] = s.get(sl, 0.0) + v.sum().item(); n[sl] = n.get(sl, 0) + v.numel()
            if dump is not None: dump.write(f"{i + j}\t{sl}\t" + " ".join(f"{x:.4f}" for x in v.tolist()) + "\n")
    m.train(); tot = sum(s.values()) / sum(n.values())
    return tot, " ".join(f"{k}={s[k]/n[k]:.4f}" for k in sorted(s)), sum(n.values())

print(f"RULER_LM {a.tag} params={n_par} layers={a.layers} d={a.d} heads={a.heads} window={a.window} tied={a.tied} mlp={not a.no_mlp} ffn={a.ffn} diet={a.diet} seq={a.seq} const_lr={a.const_lr} docs={a.docs} "
      f"steps={a.steps} batch={a.batch} ctx={a.ctx} bytes={a.steps * a.batch * a.ctx}", flush=True)
t0 = time.time(); run = 0.0
for t in range(a.steps):
    for g in opt.param_groups: g["lr"] = lr_at(t)
    x, y = batch()
    with torch.autocast("cuda", dtype=torch.bfloat16):
        loss = F.cross_entropy(m(x).float().reshape(-1, 256), y.reshape(-1))
    opt.zero_grad(set_to_none=True); loss.backward(); torch.nn.utils.clip_grad_norm_(m.parameters(), 1.0); opt.step()
    run = 0.98 * run + 0.02 * loss.item() if t else loss.item()
    if (t + 1) % a.eval_every == 0 or t + 1 == a.steps:
        tot, by, places = held()
        print(f"RULER_LM_STEP {a.tag} step={t + 1} bytes={(t + 1) * a.batch * a.ctx} train={run:.4f} held={tot:.4f} {by} places={places} s={time.time() - t0:.0f}", flush=True)
if a.dump:
    with open(a.dump, "w") as fh: held(fh)
print(f"RULER_LM_DONE {a.tag} s={time.time() - t0:.0f}", flush=True)
