#!/usr/bin/env -S python3 -I
"""A ruler: how far a symbol's row lies inside the span of other symbols' rows (the run-time thread, November 30).

    python3 tools/row_span.py STATE CODEC

Read on the host from one saved state's material line (its first three families, the encodings `E`, `E-`, `E+`, each `(A + 1)` rows
of the width `D`; `crates/engine/src/declaration.rs`, `Loci::new`) and the codec's classes (`crates/engine/src/codec.rs`; a unit is
taken as its byte, which holds where the codec founds no unit of several bytes). No card, no learning, about a second.

Why. The face is tied (`z(a) = <E(a), R r(x) + b_R> + c_a`, `crates/engine/src/face.rs`), so a transport that carries a row whole
writes any symbol. A deposit compared on a few symbols fixes its move on the span of their rows (two linear maps that agree on a
set agree on its span and nowhere else by that alone; Lean `HNN/MoveSpan`), and the move reaches another symbol by the share of
that symbol's row inside the span. On November 30 her copies and reversals, written 16 of 16 whole on digits, wrote 3 of 79 and 0
of 80 items on letters; this ruler reads the share that the guess had not read.

Each line is read twice, on the rows as stored and on the rows less the alphabet's mean row (the part every symbol shares tells no
symbol apart):
  ROW_SPAN_SPECTRUM  the rows' participation count and the directions that hold 0.5, 0.9 and 0.99 of their power;
  ROW_SPAN_SETS      the mean share of a row of one set inside the span of another set's rows, and of a row inside the rest of its
                     own set;
  ROW_SPAN_DRAWN     the mean share of a row inside K other rows drawn of the whole alphabet (the size a move must span);
  ROW_SPAN_COSINE    the mean cosine between the rows of two sets (a set that shares a direction is a key that tells its kind);
  ROW_SPAN_PLANTED   the control: a row planted as a sum of the first set's rows reads 1.000, and a row drawn at random reads
                     near K / D for a span of K rows. A ruler that could not find a planted row has measured nothing.
A ruler: nothing here enters the machine."""
import sys
import numpy as np

SETS = [('digits', '0123456789'), ('lowercase', 'abcdefghijklmnopqrstuvwxyz'), ('capitals', 'ABCDEFGHIJKLMNOPQRSTUVWXYZ'),
        ('opening', '([{'), ('closing', ')]}')]
BLOCKS = ['E', 'E-', 'E+']


def read_rows(state):
    """The three encodings of a saved state, `3 x (A + 1) x D`, and the alphabet."""
    with open(state, 'rb') as f:
        f.readline()
        decl = f.readline().split()
        a, d = int(decl[1]), int(decl[2])
        need, words, tail = 3 * (a + 1) * d, [], b''
        while len(words) < need:
            chunk = f.read(1 << 20)
            if not chunk:
                sys.exit('a material line shorter than its three encodings')
            parts = (tail + chunk).split(b' ')
            tail = parts.pop()
            words.extend(parts)
    return np.array(words[:need], dtype=np.float64).reshape(3, a + 1, d), a


def classes(codec):
    """A unit's class: its place among the codec's used units, the void's class skipped."""
    head, used = open(codec).read().split('\n')[:2]
    head = head.split()
    units = [int(u) for u in used.split()]
    void = int(head[2]) if head[0] == 'field-codec-v3' else len(units)
    return {u: (i if i < void else i + 1) for i, u in enumerate(units)}, void


def share(v, basis):
    """The share of `v`'s power inside the span of `basis`'s rows."""
    c = np.linalg.lstsq(basis.T, v, rcond=None)[0]
    p = basis.T @ c
    return float(p @ p / (v @ v))


def cosine(x, y, same):
    x = x / np.linalg.norm(x, axis=1)[:, None]
    y = y / np.linalg.norm(y, axis=1)[:, None]
    c = x @ y.T
    return float((c.sum() - len(x)) / (len(x) * (len(x) - 1))) if same else float(c.mean())


def report(blocks, alphabet, cls, void, out=print):
    rng = np.random.default_rng(20261130)
    sets = [(n, [cls[ord(c)] for c in s if ord(c) in cls]) for n, s in SETS]
    sets = [(n, s) for n, s in sets if len(s) >= 2]
    live = [c for c in range(alphabet) if c != void]
    for name, block in zip(BLOCKS, blocks):
        whole = block[:alphabet]
        for form, rows in (('stored', whole), ('less-mean', whole - whole.mean(axis=0))):
            tag = f'block={name} rows={form}'
            s = np.linalg.svd(rows[live], compute_uv=False)
            p = s * s / (s * s).sum()
            out(f'ROW_SPAN_SPECTRUM {tag} participation={1 / (p * p).sum():.1f} '
                + ' '.join(f'dims_{q}={int(np.searchsorted(np.cumsum(p), q) + 1)}' for q in (0.5, 0.9, 0.99)))
            for n, s_ in sets:
                own = np.mean([share(rows[c], rows[[x for x in s_ if x != c]]) for c in s_])
                line = f'ROW_SPAN_SETS {tag} set={n} count={len(s_)} inside_own_rest={own:.3f}'
                for m, t in sets:
                    if m != n:
                        line += f' inside_{m}={np.mean([share(rows[c], rows[t]) for c in s_]):.3f}'
                out(line)
            drawn = []
            for k in (10, 25, 61, 120):
                if k + 1 <= len(live):
                    picks = [rng.choice(live, k + 1, replace=False) for _ in range(40)]
                    drawn.append(f'inside_{k}={np.mean([share(rows[q[0]], rows[q[1:]]) for q in picks]):.3f}')
            out(f'ROW_SPAN_DRAWN {tag} ' + ' '.join(drawn))
            out(f'ROW_SPAN_COSINE {tag} ' + ' '.join(
                f'{n}:{m}={cosine(rows[s_], rows[t], n == m):.3f}' for i, (n, s_) in enumerate(sets) for m, t in sets[i:]))
            base = rows[sets[0][1]]
            planted = rng.normal(size=len(base)) @ base
            free = rng.normal(size=(40, rows.shape[1])) * np.sqrt((rows * rows).mean())
            out(f'ROW_SPAN_PLANTED {tag} span={sets[0][0]} planted={share(planted, base):.3f} '
                f'drawn={np.mean([share(v, base) for v in free]):.3f} floor={len(base) / rows.shape[1]:.3f}')


if __name__ == '__main__':
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    blocks, alphabet = read_rows(sys.argv[1])
    cls, void = classes(sys.argv[2])
    report(blocks, alphabet, cls, void)
