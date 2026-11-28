#!/usr/bin/env -S python3 -I
"""next_unit_ruler.py ROWS CUT UNITS: a ruler (the lead, November 28; the formal thread's G-Z76 of 10:58 UTC, step 2's premise). Whether the
level's state after an epoch holds the next epoch's unit.

CUT is a `read-strand-cut … past links` output on ROWS (`cut.tsv`, the known stream's anchors a row; `coarse.i32`, each epoch's read
after the level's ticks, `D₁` words on `2^(−16)` an epoch in the cut's order; `dims.tsv`); UNITS a crossing's receipt of the runs it
founded (`found-units`' `OUT.founded.tsv`, a run's octets in hex a line). For each closed epoch `j` of a row whose successor is closed
too, the level's read `x¹_j` and the next epoch's word: a held unit, or the escape where the word is none of them (the formal thread's
two paths: an unheld epoch codes as the escape and her code over its places, which both readers below pay alike, so the escape's class
is what is compared). Fitted on the even rows and read on the odd:
  unigram   the classes' counts on the even rows, each class's count and one (a ruler's smoothing), the escape among them
  level     a linear discriminant over the same classes from `x¹_j` (columns standardized; each class's mean on the even rows shrunk
            toward the grand mean by its count, one shared spherical spread, the class's prior its unigram share; the spread's scale chosen
            on a split of the even rows from eight, 1 to 128): `log p(c | x) = log π_c − |x − μ_c|² / 2s² + const`, normalized over the classes
and the code of the odd rows' next epochs in bits an epoch under each, with the level's gain over the unigram and its standard error,
beside a planted control: the same fit on `x¹_j` rows drawn at random from the even rows' (no news of the next epoch, the floor).
Outside the machine; floats at the exterior.
"""
import math
import sys

import numpy as np

sys.path.insert(0, __file__.rsplit('/', 1)[0])
from rise_cut_ruler import rows_of  # noqa: E402


def main():
    rows_f, cut_d, units_f = sys.argv[1:4]
    texts = rows_of(rows_f)
    held = [bytes.fromhex(u) for u in open(units_f).read().split()]
    index = {u: k for k, u in enumerate(held)}
    esc = len(held)
    dims = dict(line.split('\t') for line in open(f'{cut_d}/dims.tsv').read().split('\n') if line)
    d1 = int(dims['coarse'])
    coarse = np.fromfile(f'{cut_d}/coarse.i32', dtype='<i4').reshape(-1, d1).astype(np.float32) / 65536
    xs, ys, parity = [], [], []
    base = 0
    for line in open(f'{cut_d}/cut.tsv'):
        f = line.rstrip('\n').split('\t')
        r, n = int(f[0]), int(f[1])
        anchors = [int(a) for a in f[2].split(',') if a]
        t = texts[r][:n]
        for j in range(len(anchors) - 2):
            word = t[anchors[j + 1]:anchors[j + 2]]
            xs.append(coarse[base + j])
            ys.append(index.get(word, esc))
            parity.append(r % 2)
        base += len(anchors)
    if base != len(coarse):
        sys.exit(f"NEXT_UNIT the dump holds {len(coarse)} epochs and the cut {base}")
    X, y, par = np.array(xs), np.array(ys), np.array(parity)
    used = np.unique(y[par == 0])
    remap = {c: k for k, c in enumerate(used)}
    K = len(used) + (0 if esc in remap else 1)
    if esc not in remap:
        remap[esc] = K - 1
    # a class the even rows never met reads as the escape (it is no held unit the reader has seen)
    yk = np.array([remap.get(c, remap[esc]) for c in y])
    tr, te = par == 0, par == 1
    mu, sd = X[tr].mean(0), X[tr].std(0) + 1e-6
    Z = (X - mu) / sd
    counts = np.bincount(yk[tr], minlength=K) + 1.0
    uni = -np.log2(counts / counts.sum())
    uni_bits = uni[yk[te]]
    def lda(Ztr, ytr, Zte, yte, scale):
        cnt = np.bincount(ytr, minlength=K).astype(np.float64)
        sums = np.zeros((K, Ztr.shape[1]))
        np.add.at(sums, ytr, Ztr)
        mu_c = sums / (cnt[:, None] + 1.0)  # shrunk toward the standardized grand mean, zero
        prior = np.log((cnt + 1.0) / (cnt + 1.0).sum())
        resid = Ztr - mu_c[ytr]
        var = (resid ** 2).mean() * scale
        d = (Zte ** 2).sum(1)[:, None] - 2 * Zte @ mu_c.T + (mu_c ** 2).sum(1)[None, :]
        z = prior[None, :] - d / (2 * var)
        z -= z.max(1, keepdims=True)
        logp = z - np.log(np.exp(z).sum(1, keepdims=True))
        return -logp[np.arange(len(yte)), yte] / math.log(2)

    # the spread's scale chosen on a split of the even rows
    idx = np.flatnonzero(tr)
    a, b_ = idx[: len(idx) * 3 // 4], idx[len(idx) * 3 // 4:]
    best = None
    for scale in (1.0, 2.0, 4.0, 8.0, 16.0, 32.0, 64.0, 128.0):
        c = lda(Z[a], yk[a], Z[b_], yk[b_], scale).mean()
        if best is None or c < best[0]:
            best = (c, scale)
    lam = best[1]
    lev_bits = lda(Z[tr], yk[tr], Z[te], yk[te], lam)
    rng = np.random.default_rng(76)
    Zp = Z[tr][rng.permutation(int(tr.sum()))]
    pl_bits = lda(Zp, yk[tr], Z[te], yk[te], lam)
    gain = uni_bits - lev_bits
    se = gain.std() / math.sqrt(len(gain))
    esc_share = float((yk[te] == remap[esc]).mean())
    print(f"NEXT_UNIT epochs={len(y)} fitted={int(tr.sum())} read={int(te.sum())} held={len(held)} classes={K} escape_share_read={esc_share:.3f} spread_scale={lam}")
    print(f"NEXT_UNIT unigram_bits={uni_bits.mean():.4f} level_bits={lev_bits.mean():.4f} gain={gain.mean():+.4f} (±{se:.4f}) "
          f"planted_bits={pl_bits.mean():.4f} planted_gain={(uni_bits - pl_bits).mean():+.4f}")
    held_read = yk[te] != remap[esc]
    print(f"NEXT_UNIT on_held_units read={int(held_read.sum())} unigram_bits={uni_bits[held_read].mean():.4f} level_bits={lev_bits[held_read].mean():.4f} "
          f"gain={gain[held_read].mean():+.4f}")


if __name__ == '__main__':
    main()
