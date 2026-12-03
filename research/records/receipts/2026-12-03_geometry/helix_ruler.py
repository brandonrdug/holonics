#!/usr/bin/env python3
"""Whether a worked chain is a helix in her state: a loop of the turn's phases with a rise along its turns (guess H1).

usage: helix_ruler.py CODEC ROWS [ROWS ...]

CODEC is the run's codec (its second line the class order: the class of byte b is its index there) and each ROWS her parts on
the held worked chains (`read-parts`, the rows `ring_ruler.py` reads; label, offset, written class, her face, her read). Neither
is in the tree. Each place of a chain is named by its turn (the state line it stands under, counted from the first) and its
phase in the turn, fifteen phases in the page's order (below); the fields are `u3_fields.py`'s. For each ROWS it prints, on her
unit reads:
  the loop: the phases' centroids fitted to a ring (cyclic distance) and to a line, with the shuffled 95th (phase labels
    permuted over the places), and the phases' order round the first plane;
  the rise: each phase's mean step from one turn's centroid to the next, the mean cosine between the phases' steps, and the
    same with the turns shuffled within each phase; the rise per turn against the loop's radius;
  the recurrence: inside each chain, the median cosine between the same phase one turn apart, against two different phases
    at the same distances in places; and the same split by symbol (the same phase writing different symbols, two phases
    writing the same symbol), so that a phase is not read as its symbol.
"""
import collections, os, sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from ring_ruler import rows  # noqa: E402

PHASES = ["newest settled", "older settled", "strand first", "strand later", "multiplier", "carry", "state end",
          "product x", "product m", "product answer", "product end", "sum p", "sum c", "sum answer", "sum end"]
RNG = np.random.default_rng(5)


def u3_fields():
    src = open(os.path.join(HERE, "..", "2026-12-02_unfolding", "u3_fields.py")).read()
    ns = {}
    exec(src[src.index("def fields"):src.index("tabs = []")], {"NL": "\\n"}, ns)
    return ns["fields"]


def phase(lab, before):
    if lab == "line feed":
        return {"state": 6, "first state": 6, "product": 10, "sum": 14}.get(before.split(":")[0])
    kind, _, what = lab.partition(": ")
    if kind in ("state", "first state"):
        if what.startswith("newest settled"):
            return 0
        if what.startswith("older settled"):
            return 1
        if what.startswith("strand, first place"):
            return 2
        if what.startswith("strand"):
            return 3
        if what == "multiplier":
            return 4
        if what in ("carry", "the 0"):
            return 5
    if kind in ("product", "sum"):
        base = 7 if kind == "product" else 11
        if what == "first operand":
            return base
        if what == "second operand":
            return base + 1
        if what.startswith("answer"):
            return base + 2
    return None


def turns(text):
    """The turn of each place: the count of state lines begun at or before it."""
    out, n = [], 0
    for i, line in enumerate(text.split("\n")):
        if i > 0 and " * " in line and " = " not in line:
            n += 1
        out += [n] * (len(line) + 1)
    return out


def places(path, perm, fields):
    label, off, x, logp, reads = rows(path)
    r = reads.astype(np.float64)
    r /= np.maximum(np.linalg.norm(r, axis=1, keepdims=True), 1e-12)
    by = collections.defaultdict(list)
    for i, l in enumerate(label):
        if str(l).startswith("worked"):
            by[str(l)].append(i)
    keep, ph, tu, act, pos, sym = [], [], [], [], [], []
    for a, (l, idx) in enumerate(sorted(by.items())):
        idx = sorted(idx, key=lambda i: off[i])
        text = bytes(perm[int(x[i])] for i in idx).decode("latin1")
        if not text.startswith("\n") or text.count(" * ") < 3:
            continue
        try:
            fl = dict(fields(text))
        except Exception:
            continue
        tn = turns(text)
        for j, i in enumerate(idx):
            if j not in fl:
                continue
            p = phase(fl[j], fl.get(j - 1, ""))
            if p is None or tn[j] < 1:
                continue
            keep.append(i); ph.append(p); tu.append(tn[j]); act.append(a); pos.append(j); sym.append(int(x[i]))
    return r[keep], np.array(ph), np.array(tu), np.array(act), np.array(pos), np.array(sym)


def loop(R, ph):
    n = len(PHASES)
    cen = np.array([R[ph == p].mean(0) for p in range(n)])
    iu = np.triu_indices(n, 1)
    lin = np.abs(np.arange(n)[:, None] - np.arange(n)[None])[iu]
    cyc = np.minimum(lin, n - lin)
    dd = np.linalg.norm(cen[:, None] - cen[None], axis=2)[iu]
    fl, fr = np.corrcoef(dd, lin)[0, 1], np.corrcoef(dd, cyc)[0, 1]
    null = []
    for _ in range(200):
        sh = RNG.permutation(ph)
        c2 = np.array([R[sh == p].mean(0) for p in range(n)])
        d2 = np.linalg.norm(c2[:, None] - c2[None], axis=2)[iu]
        null.append(max(np.corrcoef(d2, lin)[0, 1], np.corrcoef(d2, cyc)[0, 1]))
    X = cen - cen.mean(0)
    _, s, vt = np.linalg.svd(X, full_matrices=False)
    ang = np.angle((X @ vt[:2].T) @ np.array([1, 1j]))
    order = " ".join(str(p) for p in np.argsort(ang))
    radius = np.linalg.norm(X, axis=1).mean()
    print(f"  the loop: a ring {fr:+.2f}, a line {fl:+.2f}, shuffled 95th {np.percentile(null, 95):+.2f}; "
          f"first plane {np.round(s[:2] ** 2 / np.sum(s ** 2), 2)}; phases by angle {order}; radius {radius:.3f}")
    return radius


def steps(R, ph, tu, least=20):
    out = {}
    for p in range(len(PHASES)):
        ts = [t for t in sorted(set(tu[ph == p])) if np.sum((ph == p) & (tu == t)) >= least]
        st = [R[(ph == p) & (tu == b)].mean(0) - R[(ph == p) & (tu == a)].mean(0) for a, b in zip(ts, ts[1:]) if b == a + 1]
        if st:
            out[p] = np.mean(st, axis=0)
    return out


def mean_cos(vs):
    v = np.array([u / max(np.linalg.norm(u), 1e-12) for u in vs])
    c = v @ v.T
    return c[np.triu_indices(len(v), 1)].mean()


def rise(R, ph, tu, radius):
    m = steps(R, ph, tu)
    real = mean_cos(list(m.values()))
    null = []
    for _ in range(100):
        sh = tu.copy()
        for p in range(len(PHASES)):
            w = np.where(ph == p)[0]
            sh[w] = RNG.permutation(tu[w])
        null.append(mean_cos(list(steps(R, ph, sh).values())))
    axis = np.mean([u / np.linalg.norm(u) for u in m.values()], axis=0)
    axis /= np.linalg.norm(axis)
    pitch = np.mean([float(u @ axis) for u in m.values()])
    print(f"  the rise: {len(m)} phases with two turns or more; mean cosine of their steps {real:+.2f}, turns shuffled "
          f"{np.mean(null):+.2f} (95th {np.percentile(null, 95):+.2f}); rise a turn along the common step {pitch:.3f}, "
          f"{pitch / radius:.2f} of the loop's radius")


def recurrence(R, ph, tu, act, pos, sym):
    same, pool, moved, kin = [], [], [], []
    for a in np.unique(act):
        w = np.where(act == a)[0]
        at = {int(pos[i]): i for i in w}
        key = collections.defaultdict(list)
        for i in w:
            key[(ph[i], tu[i])].append(i)
        dist = set()
        for i in w:
            for j in key.get((ph[i], tu[i] + 1), []):
                same.append(float(R[i] @ R[j]))
                dist.add(int(pos[j] - pos[i]))
                if sym[i] != sym[j]:
                    moved.append(same[-1])
        for d in dist:
            for i in w:
                j = at.get(int(pos[i]) + d)
                if j is not None and ph[i] != ph[j]:
                    pool.append(float(R[i] @ R[j]))
                    if sym[i] == sym[j]:
                        kin.append(pool[-1])
    ms, mo = np.median(same), np.median(pool)
    print(f"  the recurrence: the same phase one turn apart {ms:.3f} ({len(same)} pairs), two phases at those distances "
          f"{mo:.3f} ({len(pool)} pairs); difference {ms - mo:+.3f}")
    print(f"    the same phase with different symbols {np.median(moved):.3f} ({len(moved)} pairs); two phases with the same "
          f"symbol {np.median(kin):.3f} ({len(kin)} pairs)")


def main():
    perm = [int(t) for t in open(sys.argv[1]).read().split("\n")[1].split()]
    fields = u3_fields()
    for path in sys.argv[2:]:
        R, ph, tu, act, pos, sym = places(path, perm, fields)
        print(f"{os.path.basename(path)}: {len(ph)} places in {len(np.unique(act))} chains of three turns or more, "
              f"turns 1 to {tu.max()}; places a phase {np.bincount(ph, minlength=len(PHASES)).tolist()}")
        radius = loop(R, ph)
        rise(R, ph, tu, radius)
        recurrence(R, ph, tu, act, pos, sym)


if __name__ == "__main__":
    main()
