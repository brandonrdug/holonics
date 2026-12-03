#!/usr/bin/env python3
"""The reader as one walk over the written passage with a carried posterior, fitted and read on her saved rows (guess N1).

usage: n1_walk.py HERE fit=ROWS:PARTS[,ROWS:PARTS ...] [NAME=ROWS:PARTS ...] [panel=NAME] [places=NAME] [kinds=K,K] [cache=DIR] [steps=N] [l2=X] [slopes=X]
                  [lr=X] [lrs=X] [zero] [mixture] [local] [agree] [ride] [own] [given] [terms] [both] [handed] [mark] [closes] [census] [potential] [intensive] [mirrored] [lrr=X] [l2r=X] [seed=N] [out=FILE] [in=FILE]

`out=FILE` keeps the fitted rates (written at each printed step) and `in=FILE` starts from kept ones (`steps=0` then reads
without fitting). `lr` is the descent's step for the rates and `lrs` the step for their slopes over her read (both 0.05
where not given); a fit of the slopes begun from the rates fitted with `zero` takes `in=` that fit. With `local` the carried
posterior is held between places (read at the next place, never trained through), so each rate is credited by the code of its
own place alone: the covector an engine can take with no pass back along the passage.
With `agree` the walkers' odds against none take, before the symbol is read, her face's agreement with what they offer,
(A <p, f>)^kappa (A the alphabet's count, f the walkers' own face), kappa one number fitted from zero: at kappa zero the join
is her face's vote, at one it is the join the reader was built with (`HolonicsResearch.HNN.WalkerJoin.built_eq_voted`).

With `own` the descent also takes the walk's own code of the written symbol (its mass on the symbol, the mass on none and on
holders spread over the alphabet). With `own given` that comparison credits only a choice among reading targets, at its own
place: an entry's address and hand, and which reading move a walker makes; the entering share, a hold, a stay and a leaving take
the joint code alone (where the walk reads is the reader's own question, whether it is believed is the join's). With `terms` the
entries' rates read, in place of her read at the place, the log-weights the reader as built gives its kinds there (the parts
rows' seventh column: her read and her question's mean read through the kinds' own trained rows), so an entry's slopes are a
combination of rows the line already trained. With `handed` a walker's biases by its next place are its hand's own.
With `terms both` an entry's rates read the kinds' log-weights and, beside them, her read at the place through slopes of
their own (begun at zero; their step `lrr` and their weight in the descent's penalty `l2r`): the part of an address the kinds'
rows do not hold.
With `mark` a reading walker has one move more, to the unit's mark: it offers the mark the boundary chart declares (the line
feed), whatever place it stands at, and is done once the mark is read; a walker at its operand's end closes its unit by it.
With `mark closes` (beside `own given`) the walk's own comparison also credits a reading walker's choice between the hold and
the move to the mark, the two held at their joint share: the mark reads no place of the passage, so no symbol the passage holds
by chance credits it, and a hold's mass stands in the walk's own code spread over the alphabet as the rest's does.
With `potential` the particles' phase carries a chemical potential over the act, the nats the joined face has gained over her
face alone at the act's places so far: a particle condenses from the vapour (none) with it and leaves for the vapour against it,
so where the particles have cost her they stop entering and leave, and where they have paid they stay.
With `potential intensive` the potential is the gain a place, the nats gained over the act's places so far over their count:
a chemical potential is intensive, and a sum over the act grows with its length (N1z of `GUESSES.md`).
With `mirrored` a backward walker reads the kind of the place it is about to read in its own direction of motion: a figure's
first place is the figure's last place it meets, and the unit's last figure its first (the walk's record §14.2, local detailed
balance: a junction is one junction whichever way a particle crosses it, and a reversal is a copy reflected at its operand's
edge). Without it both hands read the kinds in the passage's written order.
With `census` (beside `own given`) the walk's own code spreads the mass on no reading walker as a walker entered at any written
place reads, the share of the written symbol among the passage's written places, in place of the alphabet's flat share, and the
own comparison also credits the entering share: a walker that reads a symbol the passage holds by chance earns nothing.

HERE is this file's folder (`u3_fields.py` names a worked chain's places by field). Each ROWS is a panel (name, prompt,
reference; tab separated, a line feed written as backslash n) and each PARTS the lead's `read-kind-parts ... head reads` rows
on it at one state (per reference place: label, offset in the act, the written symbol's class, her face's codes on 2^-20
bits, ..., her read at the place on 2^-16 last). `ROWS:PARTS:lined` lays each row after its kind's previous row as a known
record, as the lead's lined reads do. None is in the tree; the outputs are means and counts.

The walk. The passage is the prompt and the reference; a place of the ground (the space) or a unit's mark (the line feed)
parts it into figures, and the marks part it into units. Before each written place the posterior holds a mass on no
walker, a mass on walkers about to read a source place (forward or backward), and a mass on walkers holding a place. Between
two written places a reading walker steps, skips to the first, second or third ground ahead, skips to the next unit, holds
its place, or leaves; a holding walker stays, reads on from its place or from a ground ahead, or leaves; the mass on no
walker (with what left) enters at an address or stays. An address is a unit (her own, one of the four behind, any unit
behind, or any place), a figure counted from the unit's first or last (one to five, or the unit's closing mark), and the
figure's first or last place. Each choice's log-odds are a row over her read at the place and a bias; a walker's moves also
take a bias by what its next place is (inside a figure, a figure's last place, the ground, a mark) and whether that place
stands in its unit's first or last figure. A move whose target is not yet written is a leaving. The joined face is the
posterior's predictive: her face at the mass on no walker and on holding walkers, and each reading walker's symbol at its
mass. Bayes's rule carries the posterior across the written symbol; a walker that read another symbol is gone.

The join. By default her face votes among the walkers: a walker's share is its mass times her face's share of the symbol it
would read, the joined face q(c) = p(c) ((1 - rho) + rho f(c)/<p, f>), f the walkers' own face and rho their mass, and a
walker that read the written symbol gains 1/<p, f> against none. With `mixture` the joined face is the plain mixture
(1 - rho) p + rho f, the guess N1 as first fixed.

The fit is the descent of the fit rows' code under the joined face (Adam; her read scaled by one number), on the alternate
half of each kind of row, the other half read. With `zero` every slope stays at zero (each move's rate one number). Reads:
each set of rows by kind of row in bits a row, her face alone beside the walk, with the rows whose every place has the
written symbol on top of the joined face (a ruler) and the expected whole writes with the reference given (the sum over rows
of 2^-bits: what a founding is read by); with `panel=NAME`, that set by field in bits a place, with the mass on
reading walkers and the share of that mass on the written symbol, and the chains in nats a step.
"""
import collections
import os
import sys

import numpy as np
import torch

torch.set_default_dtype(torch.float64)  # the voted join's lift is a ratio whose return squares its denominator: single words overflow there
torch.set_num_threads(int(os.environ.get("N1_THREADS", "2")))
K, KF, U = 3, 5, 4
NF = 2 * KF + 1
A_MOVES = ["step", "skip 1", "skip 2", "skip 3", "next unit", "hold", "leave"]
MARK = None  # the class of the unit's mark, set once the rows are read
S_MOVES = ["stay", "read on", "from ground 1", "from ground 2", "from ground 3", "leave"]
UNITS = ["her own unit"] + [f"{u} behind" for u in range(1, U + 1)] + ["any unit behind", "any place"]
FIGS = [f"figure {k} from the first" for k in range(1, KF + 1)] + [f"figure {k} from the last" for k in range(1, KF + 1)] + ["the closing mark"]
NL = "\\n"


def load_parts(path, cache):
    tag = os.path.basename(os.path.dirname(os.path.abspath(path))) + "_" + os.path.basename(path) + ".3.npz"
    if cache and os.path.exists(os.path.join(cache, tag)):
        d = np.load(os.path.join(cache, tag), allow_pickle=False)
        return d["label"], d["off"], d["x"], d["logp"], d["reads"], d["act"], d["terms"]
    label, off, x, logp, reads, act, terms = [], [], [], [], [], [], []
    for line in open(path):
        w = line.rstrip("\n").split("\t")
        label.append(w[0])
        off.append(int(w[1]))
        x.append(int(w[2]))
        act.append(int(w[8].split()[3]))
        lp = -np.array(w[3].split(), dtype=np.float64) / 2.0**20
        lp -= lp.max()
        lp -= np.log2(np.exp2(lp).sum())
        logp.append(lp.astype(np.float32))
        reads.append((np.array(w[-1].split(), dtype=np.float64) / 65536.0).astype(np.float32))
        terms.append((np.array(w[6].split(), dtype=np.float64) / 65536.0).astype(np.float32))
    out = (np.array(label), np.array(off), np.array(x), np.stack(logp), np.stack(reads), np.array(act), np.stack(terms))
    if cache:
        os.makedirs(cache, exist_ok=True)
        np.savez(os.path.join(cache, tag), label=out[0], off=out[1], x=out[2], logp=out[3], reads=out[4], act=out[5], terms=out[6])
    return out


class Row:
    pass


def build(rows_path, parts_path, cache, charmap, lined=None):
    texts, last = {}, {}
    for line in open(rows_path):
        f = line.rstrip("\n").split("\t")
        texts[f[0]] = [f[1].replace(NL, "\n"), f[2].replace(NL, "\n")]
    if lined:  # each row laid after its kind's previous row as a known record (the first after the kind's last)
        kinds = collections.defaultdict(list)
        for name in texts:
            kinds[":".join(name.split(":")[:2])].append(name)
        whole = {name: texts[name][0] + texts[name][1] + "\n" for name in texts}
        for names in kinds.values():
            for i, name in enumerate(names):
                texts[name][0] = whole[names[i - 1]] + texts[name][0]
    label, off, x, logp, reads, act, terms = load_parts(parts_path, cache)
    by = collections.defaultdict(list)
    for i, lab in enumerate(label):
        by[str(lab)].append(i)
    rows = []
    for lab, idx in by.items():
        idx = np.array(sorted(idx, key=lambda i: off[i]))
        prompt, ref = texts[lab]
        n = len(idx)
        if n == len(ref) + 1:
            ref = ref + "\n"
        assert n == len(ref) and list(off[idx]) == list(range(n)), (lab, n, len(ref))
        assert int(act[idx[0]]) == len(prompt), (lab, int(act[idx[0]]), len(prompt))
        for ch, c in zip(ref, x[idx]):
            assert charmap.setdefault(ch, int(c)) == int(c), (lab, ch, c, charmap[ch])
        r = Row()
        r.label, r.kind, r.prompt, r.ref = lab, ":".join(lab.split(":")[:2]), prompt, ref
        r.x, r.logp, r.reads, r.terms = x[idx], logp[idx], reads[idx], terms[idx]
        rows.append(r)
    return rows


def lay(r, charmap):
    """The passage's static tables: classes, figures, units, the grounds ahead and behind, the addresses' labels."""
    text = r.prompt + r.ref
    T, a = len(text), len(r.prompt)
    cls = np.array([charmap.get(ch, 100000 + ord(ch)) for ch in text])
    assert list(cls[a:]) == list(r.x)
    sep = np.array([ch in " \n" for ch in text])
    mark = np.array([ch == "\n" for ch in text])
    unit = np.concatenate([[0], np.cumsum(mark)[:-1]])  # a mark belongs to the unit it closes
    # figures: (first, last) runs of places that are not separators, by unit
    figs = collections.defaultdict(list)
    s = 0
    while s < T:
        if sep[s]:
            s += 1
            continue
        e = s
        while e + 1 < T and not sep[e + 1]:
            e += 1
        figs[unit[s]].append((s, e))
        s = e + 1
    phi = np.where(mark, 3, np.where(sep, 2, 0))
    phib = phi.copy()  # the kinds read in a backward walker's direction: a figure's first place is the last it meets
    lab = np.zeros((T, NF, 2), dtype=np.float32)
    labq = np.zeros((T, KF, 2), dtype=np.float32)
    ns, ne = np.zeros(T, dtype=np.float32), np.zeros(T, dtype=np.float32)
    qunit = unit[a - 1] if a > 0 else -1
    for u, fl in figs.items():
        for k, (s, e) in enumerate(fl):
            phi[e] = 1
            phib[s] = 1
            if k < KF:
                lab[s, k, 0] = lab[e, k, 1] = 1
            if len(fl) - 1 - k < KF:
                lab[s, KF + len(fl) - 1 - k, 0] = lab[e, KF + len(fl) - 1 - k, 1] = 1
        s, e = fl[0]
        ns[s:min(e + 2, T)] = 1
        s, e = fl[-1]
        if u != qunit:
            ne[max(s - 1, 0):e + 1] = 1
        if u == qunit:  # the question's unit as it stood when her act began
            fq = [(s, e) for s, e in fl if e < a]
            for k, (s, e) in enumerate(fq):
                if len(fq) - 1 - k < KF:
                    labq[s, len(fq) - 1 - k, 0] = labq[e, len(fq) - 1 - k, 1] = 1
            if fq:
                s, e = fq[-1]
                ne[max(s - 1, 0):e + 1] = 1
    lab[mark, 2 * KF, :] = 1
    seps = np.flatnonzero(sep)
    marks = np.flatnonzero(mark)
    Gf = np.full((K, T), -1)
    Gb = np.full((K, T), -1)
    Lf = np.full(T, -1)
    for n in range(T):
        j = np.searchsorted(seps, n, side="right" if sep[n] else "left")
        for k in range(K):
            if j + k < len(seps):
                Gf[k, n] = seps[j + k]
        j = np.searchsorted(seps, n, side="left" if sep[n] else "right") - 1
        for k in range(K):
            if j - k >= 0:
                Gb[k, n] = seps[j - k]
        j = np.searchsorted(marks, n, side="left")
        if j < len(marks) and marks[j] + 1 < T:
            Lf[n] = marks[j] + 1
    r.T, r.a, r.n = T, a, T - a
    r.cls, r.unit, r.phi, r.phib, r.ns, r.ne, r.lab, r.labq, r.Gf, r.Gb, r.Lf = cls, unit, phi, phib, ns, ne, lab, labq, Gf, Gb, Lf
    r.px = np.exp2(r.logp[np.arange(r.n), r.x]).astype(np.float32)


class Batch:
    def __init__(self, rows, scale):
        B, Tm, Nm = len(rows), max(r.T for r in rows) + 1, max(r.n for r in rows)
        D = rows[0].reads.shape[1]
        z = lambda *s, dt=torch.float64: torch.zeros(*s, dtype=dt)
        self.B, self.Tm, self.Nm = B, Tm, Nm
        self.cls = torch.full((B, Tm), -1, dtype=torch.long)
        self.unit, self.phi, self.phib = z(B, Tm, dt=torch.long), z(B, Tm, dt=torch.long), z(B, Tm, dt=torch.long)
        self.ns, self.ne = z(B, Tm), z(B, Tm)
        self.lab, self.labq = z(B, Tm, NF, 2), z(B, Tm, KF, 2)
        self.Gf = torch.full((B, K, Tm), Tm - 1, dtype=torch.long)
        self.Gb = torch.full((B, K, Tm), Tm - 1, dtype=torch.long)
        self.Lf = torch.full((B, Tm), Tm - 1, dtype=torch.long)
        self.a, self.n = torch.tensor([r.a for r in rows]), torch.tensor([r.n for r in rows])
        self.x, self.px, self.reads = z(B, Nm, dt=torch.long), torch.ones(B, Nm), z(B, Nm, D)
        self.terms = z(B, Nm, rows[0].terms.shape[1])
        self.pmark, self.ismark = z(B, Nm), z(B, Nm)
        self.aunit = torch.tensor([int(r.unit[r.a - 1]) if r.a > 0 else -1 for r in rows])
        for b, r in enumerate(rows):
            T = r.T
            self.cls[b, :T] = torch.from_numpy(r.cls)
            self.unit[b, :T] = torch.from_numpy(r.unit)
            self.unit[b, T:] = int(r.unit[-1]) + 1000
            self.phi[b, :T] = torch.from_numpy(r.phi)
            self.phib[b, :T] = torch.from_numpy(r.phib)
            self.ns[b, :T], self.ne[b, :T] = torch.from_numpy(r.ns), torch.from_numpy(r.ne)
            self.lab[b, :T], self.labq[b, :T] = torch.from_numpy(r.lab), torch.from_numpy(r.labq)
            for k in range(K):
                g = torch.from_numpy(r.Gf[k])
                self.Gf[b, k, :T] = torch.where(g < 0, torch.tensor(Tm - 1), g)
                g = torch.from_numpy(r.Gb[k])
                self.Gb[b, k, :T] = torch.where(g < 0, torch.tensor(Tm - 1), g)
            g = torch.from_numpy(r.Lf)
            self.Lf[b, :T] = torch.where(g < 0, torch.tensor(Tm - 1), g)
            self.x[b, :r.n], self.px[b, :r.n] = torch.from_numpy(r.x), torch.from_numpy(r.px)
            self.reads[b, :r.n] = torch.from_numpy(r.reads) / scale
            self.terms[b, :r.n] = torch.from_numpy(r.terms)
            if MARK is not None:
                self.pmark[b, :r.n] = torch.from_numpy(np.exp2(r.logp[:, MARK].astype(np.float64)))
                self.ismark[b, :r.n] = torch.from_numpy((r.x == MARK).astype(np.float64))
        self.psrc = torch.full((B, Nm, Tm), 1e-9)
        for b, r in enumerate(rows):
            known = r.cls < r.logp.shape[1]
            ps = np.exp2(r.logp[:, np.where(known, r.cls, 0)].astype(np.float64)) * known[None, :] + 1e-9
            self.psrc[b, :r.n, :r.T] = torch.from_numpy(ps.astype(np.float32))
        self.pos = torch.arange(Tm)[None, :]


class Walk(torch.nn.Module):
    def __init__(self, D, zero, tilted=True, local=False, agree=False, alphabet=257, terms=0, handed=False, given=False, marked=False, both=False, closes=False, census=False, potential=False, intensive=False, mirrored=False):
        super().__init__()
        self.potential = potential
        self.intensive = intensive and potential
        self.mirrored = mirrored
        self.both = both and bool(terms)
        self.closes = closes and marked and given
        self.census = census and given
        self.local, self.terms, self.handed, self.given, self.marked = local, terms, handed, given, marked
        nA = 7 + int(marked)  # with `mark`, the eighth move: to the unit's mark
        self.reading = [0, 1, 2, 3, 4] + ([7] if marked else [])
        De = terms if terms else D  # what an entry's rates read: her read at the place, or the kinds' log-weights there
        self.alphabet = alphabet
        self.kappa = torch.nn.Parameter(torch.zeros(())) if agree else None
        P = torch.nn.Parameter
        self.zero, self.tilted = zero, tilted
        self.WA, self.WS = P(torch.zeros(nA, D)), P(torch.zeros(len(S_MOVES), D))
        cA = torch.zeros(nA, 4)
        cA[0] = 4.0
        cS = torch.zeros(len(S_MOVES), 4)
        cS[0] = 2.0
        if handed:  # a walker's biases by its next place are its hand's own (forward, backward)
            self.cA, self.cAs, self.cAe = P(torch.stack([cA, cA])), P(torch.zeros(2, nA)), P(torch.zeros(2, nA))
            self.cS = P(torch.stack([cS, cS]))
        else:
            self.cA, self.cAs, self.cAe = P(cA), P(torch.zeros(nA)), P(torch.zeros(nA))
            self.cS = P(cS)
        self.w_ent, self.b_ent = P(torch.zeros(De)), P(torch.tensor(-2.0))
        self.w_dir, self.b_dir = P(torch.zeros(De)), P(torch.tensor(2.0))
        self.W_unit, self.b_unit = P(torch.zeros(len(UNITS), De)), P(torch.zeros(len(UNITS)))
        self.W_fig, self.b_fig = P(torch.zeros(NF, De)), P(torch.zeros(NF))
        self.w_edge, self.b_edge = P(torch.zeros(De)), P(torch.tensor(0.0))
        if self.both:  # beside the kinds' log-weights, her read at the place through an entry's own slopes
            self.r_ent, self.r_dir, self.r_edge = P(torch.zeros(D)), P(torch.zeros(D)), P(torch.zeros(D))
            self.R_unit, self.R_fig = P(torch.zeros(len(UNITS), D)), P(torch.zeros(NF, D))

    def slopes(self):
        return [self.WA, self.WS, self.w_ent, self.w_dir, self.W_unit, self.W_fig, self.w_edge]

    def residual(self):
        return [self.r_ent, self.r_dir, self.r_edge, self.R_unit, self.R_fig] if self.both else []

    def forward(self, bt, detail=False):
        B, Tm = bt.B, bt.Tm
        dev = bt.cls
        none = torch.ones(B)
        act = [torch.zeros(B, Tm), torch.zeros(B, Tm)]
        sus = [torch.zeros(B, Tm), torch.zeros(B, Tm)]
        # with `potential`: the particles' chemical potential over the act, the nats their phase has gained over her face so far
        # (a state carried from place to place, never trained through)
        mu, n_mu = torch.zeros(B), torch.zeros(B)
        ll, rho, hit, tops, own = [], [], [], [], []
        feat = bt.phi  # [B, Tm]
        k0 = 0.0 if self.zero else 1.0
        for j in range(bt.Nm):
            live = (j < bt.n)
            tt = bt.a + j
            pot = mu / n_mu.clamp(min=1.0) if self.intensive else mu
            written = (bt.pos < tt[:, None]).float()
            h = bt.reads[:, j, :] * k0
            he = bt.terms[:, j, :] * k0 if self.terms else h
            la, ls = h @ self.WA.T, h @ self.WS.T
            z0 = torch.zeros(())
            xe, xd, xg = (h @ self.r_ent, h @ self.r_dir, h @ self.r_edge) if self.both else (z0, z0, z0)
            xu, xf = (h @ self.R_unit.T, h @ self.R_fig.T) if self.both else (z0, z0)
            ent = torch.sigmoid(he @ self.w_ent + self.b_ent + xe + (pot if self.potential else 0.0))
            pf_dir = torch.sigmoid(he @ self.w_dir + self.b_dir + xd)
            pu = torch.softmax(he @ self.W_unit.T + self.b_unit + xu, dim=1)
            pf = torch.softmax(he @ self.W_fig.T + self.b_fig + xf, dim=1)
            pe1 = torch.sigmoid(he @ self.w_edge + self.b_edge + xg)
            pe = torch.stack([1 - pe1, pe1], dim=1)
            # with `potential`: a particle leaves for the vapour against the chemical potential, and condenses with it (below)
            adjA, adjS = torch.zeros(B, 1, self.WA.shape[0]), torch.zeros(B, 1, len(S_MOVES))
            if self.potential:
                adjA[:, 0, 6], adjS[:, 0, 5] = -pot, -pot
            # the walkers' moves: a softmax a place over the moves, by what the next place is
            # each hand's kinds: in the written order, or (`mirrored`) in the hand's own direction of motion
            kinds = [(feat, bt.ns, bt.ne), (bt.phib, bt.ne, bt.ns) if self.mirrored else (feat, bt.ns, bt.ne)]
            if not self.handed and not self.mirrored:
                lgA = la[:, None, :] + self.cA.T[feat] + bt.ns[..., None] * self.cAs + bt.ne[..., None] * self.cAe
                pA_both = torch.softmax(lgA + adjA, dim=2)
                pS_both = torch.softmax(ls[:, None, :] + self.cS.T[feat] + adjS, dim=2)
            pool = none.clone()
            readers, sus_new, readers_own = [], [], []
            mrk, mrk_own = torch.zeros(B), torch.zeros(B)  # the mass on walkers that moved to the unit's mark
            hold_own = torch.zeros(B)  # with `closes`: the hold's part of the pair it makes with the mark, valued at zero
            for d, (G, shift) in enumerate(((bt.Gf, 1), (bt.Gb, -1))):
                m, s_ = act[d], sus[d]
                fd, nsd, ned = kinds[d]
                if self.handed:
                    pA = torch.softmax(la[:, None, :] + self.cA[d].T[fd] + nsd[..., None] * self.cAs[d] + ned[..., None] * self.cAe[d] + adjA, dim=2)
                    pS = torch.softmax(ls[:, None, :] + self.cS[d].T[fd] + adjS, dim=2)
                elif self.mirrored:
                    pA = torch.softmax(la[:, None, :] + self.cA.T[fd] + nsd[..., None] * self.cAs + ned[..., None] * self.cAe + adjA, dim=2)
                    pS = torch.softmax(ls[:, None, :] + self.cS.T[fd] + adjS, dim=2)
                else:
                    pA, pS = pA_both, pS_both
                if self.given:
                    # the own comparison's graph: the incoming masses and the share that reads are held, and a walker's choice among its reading moves is credited
                    sA, sS = pA[..., self.reading].sum(-1, keepdim=True), pS[..., 1:5].sum(-1, keepdim=True)
                    qA, qS = pA[..., self.reading] / sA.clamp(min=1e-30) * sA.detach(), pS[..., 1:5] / sS.clamp(min=1e-30) * sS.detach()
                    md, sd = m.detach(), s_.detach()
                    ro = md * qA[..., 0] * written + sd * qS[..., 0] * written
                    for k in range(K):
                        ok = torch.gather(written, 1, G[:, k, :]) * (G[:, k, :] != Tm - 1).float()
                        ro = ro.scatter_add(1, G[:, k, :], (md * qA[..., 1 + k] + sd * qS[..., 1 + k]) * ok)
                    if d == 0:
                        ok = torch.gather(written, 1, bt.Lf) * (bt.Lf != Tm - 1).float()
                        ro = ro.scatter_add(1, bt.Lf, md * qA[..., 4] * ok)
                    readers_own.append(ro)
                    if self.marked:
                        mrk_own = mrk_own + (md * qA[..., 5]).sum(1)
                    if self.closes:
                        # the pair of the hold and the mark, held at their joint share: a covector only (each term valued at zero)
                        s2 = (pA[..., 5] + pA[..., 7]).clamp(min=1e-30)
                        qm, qh = pA[..., 7] / s2 * s2.detach(), pA[..., 5] / s2 * s2.detach()
                        mrk_own = mrk_own + (md * (qm - qm.detach())).sum(1)
                        hold_own = hold_own + (md * (qh - qh.detach())).sum(1)
                if self.marked:
                    mrk = mrk + (m * pA[..., 7]).sum(1)
                rd = m * pA[..., 0] * written + s_ * pS[..., 1] * written
                lost = (m * pA[..., 0] * (1 - written)).sum(1) + (s_ * pS[..., 1] * (1 - written)).sum(1)
                for k in range(K):
                    ok = torch.gather(written, 1, G[:, k, :]) * (G[:, k, :] != Tm - 1).float()
                    mk = m * pA[..., 1 + k] + s_ * pS[..., 2 + k]
                    rd = rd.scatter_add(1, G[:, k, :], mk * ok)
                    lost = lost + (mk * (1 - ok)).sum(1)
                if d == 0:
                    ok = torch.gather(written, 1, bt.Lf) * (bt.Lf != Tm - 1).float()
                    mk = m * pA[..., 4]
                    rd = rd.scatter_add(1, bt.Lf, mk * ok)
                    lost = lost + (mk * (1 - ok)).sum(1)
                else:
                    lost = lost + (m * pA[..., 4]).sum(1)
                sus_new.append(m * pA[..., 5] + s_ * pS[..., 0])
                pool = pool + lost + (m * pA[..., 6]).sum(1) + (s_ * pS[..., 5]).sum(1)
                readers.append(rd)
            # the entries: an address of landmarks, or any place
            tunit = torch.gather(bt.unit, 1, tt[:, None].clamp(max=Tm - 1))
            du = tunit - bt.unit
            wf = torch.einsum("bsfe,bf,be->bs", bt.lab, pf, pe)
            own_last = (bt.pos + 1 < tt[:, None]).float()
            w0 = torch.einsum("bsf,bf->bs", bt.lab[:, :, :KF, 0], pf[:, :KF]) * pe[:, :1] + torch.einsum("bsf,bf->bs", bt.lab[:, :, :KF, 1], pf[:, :KF]) * pe[:, 1:] * own_last
            inq = (tunit == bt.aunit[:, None]).float()
            w0 = w0 + inq * torch.einsum("bsfe,bf,be->bs", bt.labq, pf[:, KF:2 * KF], pe)
            E = pu[:, :1] * (du == 0).float() * w0
            for u in range(1, U + 1):
                E = E + pu[:, u:u + 1] * (du == u).float() * wf
            E = E + pu[:, U + 1:U + 2] * (du >= 1).float() * wf / tunit.clamp(min=1).float()
            E = (E + pu[:, U + 2:U + 3] / tt[:, None].clamp(min=1).float()) * written
            entries = (pool * ent)[:, None] * E
            readers[0] = readers[0] + pf_dir[:, None] * entries
            readers[1] = readers[1] + (1 - pf_dir)[:, None] * entries
            if self.given:
                # with `census` the own comparison also credits the entering share: an entry pays where its address reads the
                # written symbol more often than a walker entered at any written place does
                eo = (pool.detach() * ent if self.census else (pool * ent).detach())[:, None] * E
                readers_own = [readers_own[0] + pf_dir[:, None] * eo, readers_own[1] + (1 - pf_dir)[:, None] * eo]
            none_new = pool - entries.sum(1)
            # the written symbol, and Bayes's rule
            xj, pxj = bt.x[:, j], bt.px[:, j]
            match = (bt.cls == xj[:, None]).float()
            if self.tilted and self.kappa is not None:
                # her face's agreement with what the walkers offer, taken before the symbol: their odds against none times (A <p, f>)^kappa
                # (the mark's walkers are readers with the others, as the engine weighs them: the masses sum to one)
                r_all = readers[0].sum(1) + readers[1].sum(1) + mrk
                p_r = ((readers[0] + readers[1]) * bt.psrc[:, j, :]).sum(1) + mrk * bt.pmark[:, j]
                s = torch.where(r_all > 1e-30, (self.alphabet * p_r / r_all.clamp(min=1e-30)).clamp(min=1e-30) ** self.kappa, torch.ones_like(r_all))
                z = (none_new + sus_new[0].sum(1) + sus_new[1].sum(1) + r_all * s).clamp(min=1e-30)
                readers = [readers[0] * (s / z)[:, None], readers[1] * (s / z)[:, None]]
                mrk = mrk * s / z
                none_new, sus_new = none_new / z, [sus_new[0] / z[:, None], sus_new[1] / z[:, None]]
            h0, h1 = readers[0] * match, readers[1] * match
            hm = mrk * bt.ismark[:, j]
            held = none_new + sus_new[0].sum(1) + sus_new[1].sum(1)
            if self.tilted:
                # her face votes among the walkers: a walker's share is its mass times her face's share of its symbol
                r_all = readers[0].sum(1) + readers[1].sum(1) + mrk
                p_r = ((readers[0] + readers[1]) * bt.psrc[:, j, :]).sum(1) + mrk * bt.pmark[:, j]
                lift = r_all / p_r.clamp(min=1e-30)
                h0, h1, hm = h0 * (lift * pxj)[:, None], h1 * (lift * pxj)[:, None], hm * lift * pxj
            q = held * pxj + h0.sum(1) + h1.sum(1) + hm
            q = torch.where(live, q, torch.ones_like(q)).clamp(min=1e-30)
            ll.append(torch.where(live, torch.log2(q), torch.zeros_like(q)))
            if self.potential:
                mu = (mu + torch.where(live, torch.log(q) - torch.log(pxj.clamp(min=1e-30)), torch.zeros_like(q))).detach()
                n_mu = n_mu + live.float()
            # the walk's own code of the written symbol, as a receiver in its own right: its mass on the symbol, the rest spread over the alphabet
            if self.given and self.census:
                # the null is the walker entered at any written place: the share of the written symbol among the written places
                c_x = (written * match).sum(1) / written.sum(1).clamp(min=1.0)
                q_own = ((held.detach() + hold_own) * c_x + ((readers_own[0] + readers_own[1]) * match).sum(1) + mrk_own * bt.ismark[:, j]).clamp(min=1e-30)
            elif self.given:
                q_own = ((held.detach() + hold_own) / self.alphabet + ((readers_own[0] + readers_own[1]) * match).sum(1) + mrk_own * bt.ismark[:, j]).clamp(min=1e-30)
            else:
                q_own = (held / self.alphabet + ((readers[0] + readers[1]) * match).sum(1) + mrk * bt.ismark[:, j]).clamp(min=1e-30)
            own.append(torch.where(live, torch.log2(q_own), torch.zeros_like(q_own)))
            if detail:
                r_all = readers[0].sum(1) + readers[1].sum(1) + mrk
                rho.append(r_all)
                hit.append((((readers[0] + readers[1]) * match).sum(1) + mrk * bt.ismark[:, j]) / r_all.clamp(min=1e-30))
                tops.append((held, (readers[0] + readers[1]) * (lift[:, None] if self.tilted else 1.0), mrk * (lift if self.tilted else 1.0)))
            lv = live.float()
            off_end = h1[:, 0]
            none = lv * (none_new * pxj + off_end + hm) / q + (1 - lv)
            sus = [lv[:, None] * sus_new[0] * (pxj / q)[:, None], lv[:, None] * sus_new[1] * (pxj / q)[:, None]]
            act = [lv[:, None] * torch.cat([torch.zeros(B, 1), h0[:, :-1]], dim=1) / q[:, None], lv[:, None] * torch.cat([h1[:, 1:], torch.zeros(B, 1)], dim=1) / q[:, None]]
            if self.local:
                # the carried posterior is a state read at the next place and never trained through: every rate is credited by its own place's code alone
                none, sus, act = none.detach(), [v.detach() for v in sus], [v.detach() for v in act]
        self.own_ll = torch.stack(own, dim=1)
        return torch.stack(ll, dim=1), (rho, hit, tops)


def buckets(rows, size, budget=1_500_000):
    """Rows of like length together, a group no larger than `size` rows nor than `budget` (rows by places by written places)."""
    out, cur = [], []
    for r in sorted(rows, key=lambda r: r.T):
        if cur and (len(cur) >= size or (len(cur) + 1) * (r.T + 1) * r.n > budget):
            out.append(cur)
            cur = []
        cur.append(r)
    if cur:
        out.append(cur)
    return out


def read(model, rows, scale, A):
    """Per row: bits by place under the walk and under her face alone, the readers' mass, its share on the symbol, the top."""
    out = {}
    with torch.no_grad():
        for grp in buckets(rows, 64):
            bt = Batch(grp, scale)
            ll, (rho, hit, tops) = model(bt, detail=True)
            for b, r in enumerate(grp):
                top = np.zeros(r.n, dtype=bool)
                for j in range(r.n):
                    held, rd, mkj = tops[j]
                    pj = np.exp2(r.logp[j].astype(np.float64))
                    w_ = np.zeros(A)
                    np.add.at(w_, np.clip(r.cls[:r.T], 0, A - 1), np.where(r.cls[:r.T] < A, rd[b, :r.T].numpy(), 0.0))
                    if MARK is not None:
                        w_[MARK] += mkj[b].item()
                    q = pj * (held[b].item() + w_) if model.tilted else held[b].item() * pj + w_
                    top[j] = q.argmax() == r.x[j]
                out[r.label] = (-ll[b, :r.n].numpy(), -np.log2(r.px), np.array([rho[j][b].item() for j in range(r.n)]), np.array([hit[j][b].item() for j in range(r.n)]), top)
    return out


def main():
    here = sys.argv[1]
    opts = dict(a.split("=", 1) for a in sys.argv[2:] if "=" in a)
    flags = [a for a in sys.argv[2:] if "=" not in a]
    cache, steps, l2 = opts.pop("cache", None), int(opts.pop("steps", "300")), float(opts.pop("l2", "1e-4"))
    panel, seed = opts.pop("panel", None), int(opts.pop("seed", "0"))
    out, inp = opts.pop("out", None), opts.pop("in", None)
    lr = float(opts.pop("lr", "0.05"))
    lrs = float(opts.pop("lrs", str(lr)))
    lrr, l2r = float(opts.pop("lrr", str(lrs))), float(opts.pop("l2r", "1e-3"))
    share = opts.pop("slopes", None)
    by_place = opts.pop("places", None)
    places_kinds = [k for k in opts.pop("kinds", "").split(",") if k]
    zero = "zero" in flags
    torch.manual_seed(seed)
    charmap, sets = {}, {}
    fit_rows = []
    for pair in opts.pop("fit").split(","):
        fit_rows += build(*pair.split(":")[:2], cache, charmap, *pair.split(":")[2:])
    for name, pair in opts.items():
        sets[name] = build(*pair.split(":")[:2], cache, charmap, *pair.split(":")[2:])
    for r in fit_rows + [r for rs in sets.values() for r in rs]:
        lay(r, charmap)
    global MARK
    MARK = charmap["\n"]
    if "mark" in flags:
        A_MOVES.append("to the mark")
    A = fit_rows[0].logp.shape[1]
    scale = float(np.concatenate([r.reads for r in fit_rows]).std())
    seen, fit, held = collections.Counter(), [], []
    for r in fit_rows:
        seen[r.kind] += 1
        (fit if seen[r.kind] % 2 == 1 else held).append(r)
    print(f"fit rows {len(fit)} ({sum(r.n for r in fit)} places), the other half {len(held)} ({sum(r.n for r in held)} places); her read {fit[0].reads.shape[1]} coordinates on a scale of {scale:.4f}; alphabet {A}; grounds ahead {K}, figures from an edge {KF}, units behind {U}")
    model = Walk(fit[0].reads.shape[1], zero, "mixture" not in flags, "local" in flags, "agree" in flags, A,
                 fit[0].terms.shape[1] if "terms" in flags else 0, "handed" in flags, "given" in flags, "mark" in flags, "both" in flags, "closes" in flags,
                 "census" in flags, "potential" in flags, "intensive" in flags, "mirrored" in flags)
    if inp:
        kept, mine = torch.load(inp), model.state_dict()
        for k_, v in list(kept.items()):
            if "mark" in flags and k_ in ("WA", "cA", "cAs", "cAe") and k_ in mine:
                ax = {"WA": 0, "cA": v.dim() - 2, "cAs": v.dim() - 1, "cAe": v.dim() - 1}[k_]
                if v.shape[ax] == 7:  # rates kept before `mark`: the new move starts a little under the leaving where a bias stands by the next place, and at zero elsewhere
                    new = (v.select(ax, 6) - 1.0 if k_ == "cA" else torch.zeros_like(v.select(ax, 6))).unsqueeze(ax)
                    v = kept[k_] = torch.cat([v, new], dim=ax)
            if k_ in mine and mine[k_].shape != v.shape:
                if mine[k_].shape == (2,) + tuple(v.shape):  # rates kept before `handed`: each hand starts from the shared biases
                    kept[k_] = torch.stack([v, v])
                elif tuple(v.shape) == (2,) + tuple(mine[k_].shape) and "mirrored" in flags:  # one landscape for both hands (`mirrored` without `handed`): the forward hand's biases, read in each hand's own direction
                    kept[k_] = v[0].clone()
                else:  # an entry's slopes over her read do not carry to slopes over the kinds' log-weights: they start at zero
                    assert float(v.abs().max()) == 0.0 or "terms" in flags, k_
                    del kept[k_]
        model.load_state_dict(kept, strict=False)  # rates kept before `agree` existed hold no kappa: it starts at zero
    if share is not None:  # a founding at a share of the fit: every slope over her read times this number, the rates' own biases as they stand
        with torch.no_grad():
            for w in model.slopes():
                w.mul_(float(share))
    ride = "ride" in flags
    owned = "own" in flags  # the descent also takes the walk's own code of the written symbol (its mass on it, the rest flat over the alphabet): the fovea's own comparison of December 2
    if ride:  # a walker rides the landmarks alone: its moves' slopes over her read stand at zero and are not fitted, and her read names the entries
        with torch.no_grad():
            model.WA.zero_()
            model.WS.zero_()
    if steps:
        slope_ids = set(id(w) for w in model.slopes())
        held_ids = {id(model.WA), id(model.WS)} if ride else set()
        resid_ids = set(id(w) for w in model.residual())
        opt = torch.optim.Adam([{"params": [w for w in model.parameters() if id(w) not in slope_ids and id(w) not in resid_ids], "lr": lr},
                                {"params": [w for w in model.slopes() if id(w) not in held_ids], "lr": lrs}]
                               + ([{"params": model.residual(), "lr": lrr}] if resid_ids else []))
        groups = [Batch(g, scale) for g in buckets(fit, 40)]
        places = sum(r.n for r in fit)
        for step in range(1, steps + 1):
            total = 0.0
            for gi in torch.randperm(len(groups)).tolist():
                opt.zero_grad()
                ll, _ = model(groups[gi])
                loss = -(ll.sum() + (model.own_ll.sum() if owned else 0.0)) / places * len(groups) + l2 * sum((w**2).sum() for w in model.slopes()) + l2r * sum((w**2).sum() for w in model.residual())
                if not torch.isfinite(loss):
                    print(f"fit step {step}: a group's code is not finite and is passed over", flush=True)
                    continue
                loss.backward()
                opt.step()
                total += -ll.sum().item()
            if step == 1 or step % 5 == 0 or step == steps:
                print(f"fit step {step}: {total / places:.4f} bits a place on the fit rows" + (f"; kappa {model.kappa.item():.3f}" if model.kappa is not None else ""), flush=True)
                if out:
                    torch.save(model.state_dict(), out)
    with torch.no_grad():
        sm = lambda v: torch.softmax(v, dim=0).numpy()
        print("\nthe rates with her read at zero")
        hands = list(zip(("forward", "backward"), zip(model.cA, model.cAs, model.cAe, model.cS))) if model.handed else [("either hand", (model.cA, model.cAs, model.cAe, model.cS))]
        for hand, (cA, cAs, cAe, cS) in hands:
            for nm, col in zip(("inside a figure", "a figure's last place", "the ground", "a mark"), range(4)):
                print(f"  a reading walker ({hand}) whose next place is {nm:22s}: " + ", ".join(f"{m} {p:.3f}" for m, p in zip(A_MOVES, sm(cA[:, col]))))
            print(f"  ({hand}) in its unit's first figure, added log-odds: " + ", ".join(f"{m} {v:+.2f}" for m, v in zip(A_MOVES, cAs.numpy())))
            print(f"  ({hand}) in its unit's last figure, added log-odds:  " + ", ".join(f"{m} {v:+.2f}" for m, v in zip(A_MOVES, cAe.numpy())))
            for nm, col in zip(("inside a figure", "a figure's last place", "the ground", "a mark"), range(4)):
                print(f"  a holding walker ({hand}) whose place is {nm:22s}: " + ", ".join(f"{m} {p:.3f}" for m, p in zip(S_MOVES, sm(cS[:, col]))))
        print(f"  entering {torch.sigmoid(model.b_ent).item():.3f}; forward {torch.sigmoid(model.b_dir).item():.3f}; a figure's last place {torch.sigmoid(model.b_edge).item():.3f}")
        print("  the unit: " + ", ".join(f"{m} {p:.3f}" for m, p in zip(UNITS, sm(model.b_unit))))
        print("  the figure: " + ", ".join(f"{m} {p:.3f}" for m, p in zip(FIGS, sm(model.b_fig))))
    sets = {"fit": fit, "the other half": held, **sets}
    for name, rows in sets.items():
        rd = read(model, rows, scale, A)
        by = collections.defaultdict(list)
        for r in rows:
            by[r.kind].append(r.label)
        print(f"\n{name}: {len(rows)} rows, {sum(r.n for r in rows)} places")
        print(f"{'kind of row':28} {'rows':>5} {'places':>7} | bits a row: {'her face':>9} {'the walk':>9} | whole by the top (the walk) | expected whole writes (the sum over rows of 2^-bits): her face, the walk")
        for kind in sorted(by):
            c = np.array([rd[l][0].sum() for l in by[kind]])
            f = np.array([rd[l][1].sum() for l in by[kind]])
            w = sum(bool(rd[l][4].all()) for l in by[kind])
            print(f"{kind:28} {len(c):5d} {sum(len(rd[l][0]) for l in by[kind]):7d} |            {f.mean():9.3f} {c.mean():9.3f} | {w:4d} of {len(c)} | {np.exp2(-f).sum():6.1f} {np.exp2(-c).sum():6.1f}")
        if name == by_place:  # each kind's rows by the count of the place among the row's read places: her face, the walk, the walkers' mass and its share on the written symbol
            for kind in sorted(by):
                if places_kinds and not any(k in kind for k in places_kinds):
                    continue
                longest = max(len(rd[l][0]) for l in by[kind])
                print(f"\n{kind}, by the place's count among a row's read places (rows, bits a place: her face, the walk; the walkers' mass, its share on the written symbol)")
                for k in range(longest):
                    ls = [l for l in by[kind] if len(rd[l][0]) > k]
                    f_ = np.mean([rd[l][1][k] for l in ls]); c_ = np.mean([rd[l][0][k] for l in ls])
                    rho_ = np.mean([rd[l][2][k] for l in ls]); hit_ = sum(rd[l][2][k] * rd[l][3][k] for l in ls) / max(sum(rd[l][2][k] for l in ls), 1e-9)
                    print(f"  place {k + 1:3d}: {len(ls):3d} rows | {f_:7.3f} {c_:7.3f} | {rho_:6.3f} {hit_:6.3f}")
                ls = [l for l in by[kind] if len(rd[l][0])]
                f_ = np.mean([rd[l][1][-1] for l in ls]); c_ = np.mean([rd[l][0][-1] for l in ls])
                rho_ = np.mean([rd[l][2][-1] for l in ls]); hit_ = sum(rd[l][2][-1] * rd[l][3][-1] for l in ls) / max(sum(rd[l][2][-1] for l in ls), 1e-9)
                print(f"  a row's last: {len(ls):3d} rows | {f_:7.3f} {c_:7.3f} | {rho_:6.3f} {hit_:6.3f}")
        if name == panel:
            ns, argv = {}, sys.argv
            sys.argv = [argv[0], [p for n_, p in [(k, v) for k, v in dict(a.split("=", 1) for a in argv[2:] if "=" in a).items()] if n_ == panel][0].split(":")[0]]
            exec(open(os.path.join(here, "u3_fields.py")).read().split("tabs = []")[0], ns)
            sys.argv = argv
            chains, fields = ns["chains"], ns["fields"]
            field_of = {}
            for nm, text in chains.items():
                prev, n = "a line's first place", 0
                for k, lab in fields(text) if "\n" in text else []:
                    if lab == "form":
                        n += 1
                        field_of[(nm, k)] = f"form {n} after {prev.split(' (')[0]}"
                    else:
                        field_of[(nm, k)] = lab
                        prev, n = ("a line's first place", 0) if lab == "line feed" else (lab, 0)
            n_steps = sum(1 for text in chains.values() if "\n" in text for line in text.split("\n")[1:] if " * " in line and " = " in line)
            agg = collections.defaultdict(lambda: [0, 0.0, 0.0, 0.0, 0.0, 0])
            tot = [0.0, 0.0, 0]
            for r in rows:
                c, f, rho, hit, top = rd[r.label]
                for k in range(r.n):
                    lab = field_of.get((r.label, k))
                    if lab is None:
                        continue
                    g = agg[lab]
                    g[0] += 1; g[1] += f[k]; g[2] += c[k]; g[3] += rho[k]; g[4] += rho[k] * hit[k]; g[5] += int(top[k])
                    tot[0] += f[k]; tot[1] += c[k]; tot[2] += 1
            print(f"\nthe chains by field ({tot[2]} places named, {n_steps} steps); nats a step: her face alone {tot[0] * np.log(2) / n_steps:.2f}, the walk {tot[1] * np.log(2) / n_steps:.2f}")
            print(f"{'field':66} {'places':>6} | bits a place: {'her face':>8} {'the walk':>8} | {'readers':>7} {'on the symbol':>13} {'top':>5}")
            for lab in sorted(agg):
                g = agg[lab]
                print(f"{lab:66} {g[0]:6d} |               {g[1] / g[0]:8.3f} {g[2] / g[0]:8.3f} | {g[3] / g[0]:7.3f} {g[4] / max(g[3], 1e-9):13.3f} {g[5]:5d}")


if __name__ == "__main__":
    main()
