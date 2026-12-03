#!/usr/bin/env python3
"""The ruler's walk on one synthetic passage, printed for the engine's host test of its walkers.

usage: n1_walk_vectors.py

It imports the ruler beside it (`n1_walk.py`), lays one made-up passage (letters a to h, the space as the ground, the line
feed as the unit's mark), draws her face and her read at each place of her act and every rate of the walk from a fixed seed,
runs the ruler's own `lay`, `Batch` and `Walk.forward` (`handed`, `mark`, `local`, `own given`) and prints

  - the passage's classes, her act's first place, the alphabet's count and her read's width;
  - her read at each place of her act on 2^-16 and her face's logits there on 2^-16 bits;
  - the rates in the text the engine's `WalkerRows::founded_from` takes (`walk-rates D <D> scale <s> entries read`, then one
    named line a block, the ruler's numbers in decimal);
  - per place of her act: the mass on reading walkers, its share on the written symbol, the joined face's code of the
    written symbol and the walk's own code of it, in bits;
  - the covector of the summed codes (the joined code and the own code) at every bias and at every slope, as the engine
    states it: bits a bit of logit, which is ln 2 times the ruler's gradient by a natural-log logit, and for a slope over her
    read ln 2 times her read's scale times the ruler's;
  - with `closes` and the same rates, the covector at the readers' biases and slopes (`closed`): the codes are the same, the
    pair of the hold and the mark being valued at zero;
  - with `potential intensive` and the same rates, the reads per place (`potential`) and the covector at every bias and at the
    readers', holders' and entering share's slopes (`potentiated`): the particles' chemical potential, their gain a place over
    her face so far in her act, joins the entering share's log-odds and leaves every leaving's;
  - then, under `agree` with the same rates and the move to the mark shut (its biases by the next place at -40): kappa's
    covector at kappa zero, and the reads with kappa at 0.4 (`agreed`). Why shut: under `agree` the ruler's agreement block
    divides the readers, the holders and none by their sum without the mass at the mark and leaves that mass as it stood, so
    with both words its masses sum to one and the mark's mass more, at kappa zero too (read here: the walkers' mass passed
    one at three places of this passage); the engine weighs the mark's walkers with the other readers. With the move shut
    the two say the same.

The engine's test (`crates/engine/src/field/walkers.rs`, `the_scan_and_its_return_stand_within_a_grain_of_the_rulers`) holds
this file's output as text and reads its scan and its return against it. No row of hers is read: every number here is drawn.

The passage is chosen so that the ruler's tables, which are laid from the whole passage, and the engine's, which at an open
place read the written places alone, say the same: no symbol stands twice in a row (the ruler knows a figure's last place
before the place after it is written, which only a walker about to read the last written place meets), her act stays in the
question's unit (the ruler reads an open unit's last figure from the places not yet written), and the prompt ends at a ground
(a figure that ran from the prompt into her act would be the question's last figure in the engine and none in the ruler).
"""
import os
import sys

import numpy as np
import torch

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import n1_walk as nw  # noqa: E402

PROMPT = "abc de fgh\nhgf ed cba\nbca fe gdh "
REF = "hdg ef acb\n"
CHARS = " \nabcdefgh"
D, SCALE, SEED = 3, 0.8, 20261203


def passage(rng):
    charmap = {ch: i for i, ch in enumerate(CHARS)}
    A, n = len(CHARS), len(REF)
    r = nw.Row()
    r.label, r.kind, r.prompt, r.ref = "drawn", "drawn", PROMPT, REF
    r.x = np.array([charmap[ch] for ch in REF])
    logits = rng.integers(-3 * 65536, 1, size=(n, A))
    logits[np.arange(n), r.x] += rng.integers(0, 3 * 65536, size=n)
    lp = logits.astype(np.float64) / 65536.0
    lp -= np.log2(np.exp2(lp).sum(1, keepdims=True))
    r.logp = lp.astype(np.float32)
    reads = rng.integers(-65536, 65537, size=(n, D))
    r.reads = (reads.astype(np.float64) / 65536.0).astype(np.float32)
    r.terms = np.zeros((n, 1), dtype=np.float32)
    nw.lay(r, charmap)
    nw.MARK = charmap["\n"]
    return r, charmap, logits, reads


def drawn(model, gen):
    with torch.no_grad():
        for name, p in model.named_parameters():
            if name == "kappa":
                continue
            p.add_(torch.round(0.6 * torch.randn(p.shape, generator=gen) * 1000) / 1000)


def run(model, bt, r):
    ll, (rho, hit, _) = model(bt, detail=True)
    own = model.own_ll
    rows = [(rho[j][0].item(), hit[j][0].item(), -ll[0, j].item(), -own[0, j].item()) for j in range(r.n)]
    return ll, own, rows


def main():
    rng = np.random.default_rng(SEED)
    r, charmap, logits, reads = passage(rng)
    A = len(CHARS)
    bt = nw.Batch([r], SCALE)
    gen = torch.Generator().manual_seed(SEED)
    model = nw.Walk(D, False, True, True, False, A, 0, True, True, True)  # the voted join, local credit, handed, own given, mark
    drawn(model, gen)
    print("classes " + " ".join(str(int(c)) for c in r.cls))
    print(f"act {r.a}")
    print(f"alphabet {A}")
    print(f"width {D}")
    for j in range(r.n):
        print("read " + " ".join(str(int(v)) for v in reads[j]))
    for j in range(r.n):
        print("logits " + " ".join(str(int(v)) for v in logits[j]))
    sd = {k: v.detach().numpy() for k, v in model.state_dict().items()}
    fmt = lambda v: " ".join(f"{float(x):.3f}" for x in np.asarray(v).reshape(-1))
    print(f"walk-rates D {D} scale {SCALE} entries read")
    for name in ("WA", "WS", "cA", "cAs", "cAe", "cS", "w_ent", "b_ent", "w_dir", "b_dir", "W_unit", "b_unit", "W_fig", "b_fig", "w_edge", "b_edge"):
        print(f"{name} {fmt(sd[name])}")
    ll, own, rows = run(model, bt, r)
    for row in rows:
        print("want " + " ".join(f"{v:.9f}" for v in row))
    (-(ll.sum() + own.sum())).backward()
    ln2 = float(np.log(2.0))
    g = {k: p.grad.numpy() for k, p in model.named_parameters()}
    gfmt = lambda v, s: " ".join(f"{float(x) * s:.7f}" for x in np.asarray(v).reshape(-1))
    for name in ("cA", "cAs", "cAe", "cS", "b_ent", "b_dir", "b_unit", "b_fig", "b_edge"):
        print(f"covector {name} {gfmt(g[name], ln2)}")
    for name in ("WA", "WS", "w_ent", "w_dir", "W_unit", "W_fig", "w_edge"):
        print(f"covector {name} {gfmt(g[name], ln2 * SCALE)}")
    # with `closes`, the same rates: the own comparison credits the pair of the hold and the mark (its codes are the same)
    closing = nw.Walk(D, False, True, True, False, A, 0, True, True, True, closes=True)
    closing.load_state_dict(model.state_dict())
    ll, own, _ = run(closing, bt, r)
    (-(ll.sum() + own.sum())).backward()
    g = {k: p.grad.numpy() for k, p in closing.named_parameters()}
    for name in ("cA", "cAs", "cAe"):
        print(f"closed {name} {gfmt(g[name], ln2)}")
    print(f"closed WA {gfmt(g['WA'], ln2 * SCALE)}")
    # with `potential intensive`, the same rates: the chemical potential over her act
    potent = nw.Walk(D, False, True, True, False, A, 0, True, True, True, potential=True, intensive=True)
    potent.load_state_dict(model.state_dict())
    ll, own, rows = run(potent, bt, r)
    for row in rows:
        print("potential " + " ".join(f"{v:.9f}" for v in row))
    (-(ll.sum() + own.sum())).backward()
    g = {k: p.grad.numpy() for k, p in potent.named_parameters()}
    for name in ("cA", "cAs", "cAe", "cS", "b_ent"):
        print(f"potentiated {name} {gfmt(g[name], ln2)}")
    for name in ("WA", "WS", "w_ent"):
        print(f"potentiated {name} {gfmt(g[name], ln2 * SCALE)}")
    # under `agree`, the same rates with the move to the mark shut
    agreed = nw.Walk(D, False, True, True, True, A, 0, True, True, True)
    agreed.load_state_dict(model.state_dict(), strict=False)
    with torch.no_grad():
        agreed.cA[:, 7, :] = -40.0
    model = agreed
    ll, own, _ = run(model, bt, r)
    (-(ll.sum() + own.sum())).backward()
    print(f"covector kappa {gfmt(model.kappa.grad.numpy(), 1.0)}")
    with torch.no_grad():
        model.kappa.fill_(0.4)
    _, _, rows = run(model, bt, r)
    print("kappa 0.4")
    for row in rows:
        print("agreed " + " ".join(f"{v:.9f}" for v in row))


if __name__ == "__main__":
    main()
