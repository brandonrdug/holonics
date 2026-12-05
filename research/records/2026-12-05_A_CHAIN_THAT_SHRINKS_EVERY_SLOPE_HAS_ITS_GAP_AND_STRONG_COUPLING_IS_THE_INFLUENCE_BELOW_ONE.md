# A chain that shrinks every slope has its gap, and strong coupling is the influence below one

[proved-standard in Lean; measured where marked; a thread of December 5, landmark 5 of the plan for the five statements] Status:
step 5b, curvature gives a gap in its discrete form (`HolonicsResearch/Gauge/CurvatureGap`), with Shen, Zhu and Zhu's condition
read at source and set beside its discrete twin. Gate 4 passed; no `sorry`, no axiom.

## 1. The criterion in Lean

| Statement | Lean |
|---|---|
| On a finite metric space, if a map sends every `K`-Lipschitz function to a `c·K`-Lipschitz one, every mode but the constant has `‖μ‖ ≤ c`. The proof reads the slope at the steepest pair. | `mode_le_of_contraction` |
| A coupling of the steps from `x` and `y` with mean distance at most `c·d(x, y)`, for every pair, makes the chain contract slopes by `c`. Ollivier's curvature is `κ = 1 − c`. | `contraction_of_coupling` |
| The same for a chain of finitely many moves, the moves at `x` matched to those at `y` by a bijection. | `contraction_of_moves`, `mode_le_of_moves` |
| With an invariant distance, matching each translation to itself keeps every distance: this coupling sees `c = 1`. | `translation_flat` |
| Resetting one of `n` bits at random contracts by `1 − 1/n`. So every mode is at most `1 − 1/n`, and the first bit's sign has multiple exactly `1 − 1/n`. | `cube_contracts`, `cube_mode_le`, `cube_mode_sharp` |
| Dobrushin: resetting a site at random, with the new value at `i` disagreeing with weight at most `∑_(j ∈ D) C i j`, costs at most `(1 − (1 − α)/n)·|D|` when every column of `C` sums to at most `α`. | `dobrushin_cost` |

The sources are Ollivier, *Ricci curvature of Markov chains on metric spaces* (arXiv math/0701886; its abstract, read December 5,
says positive curvature gives a spectral gap), and Dobrushin's coupling. The proofs were written from the definitions.

## 2. Shen, Zhu and Zhu's condition as one inequality

Read at source (arXiv 2204.12737, §1.2 and §4.1) for `G = SO(N)` or `SU(N)` on `ℤ^d`:

`K_S = Ric_G − sup ‖Hess S‖ = α(N + 2)/4 − 1 − 8N|β|(d − 1) > 0`,

with `α = 1` for `SO(N)` and `α = 2` for `SU(N)`. Here `Ric(u, u) = (α(N + 2)/4 − 1)|u|²` (they cite Anderson, Guionnet and
Zeitouni, (F.6)), and `|Hess S(v, v)| ≤ 8(d − 1)N|β||v|²` (their Lemma 4.1). Under it they prove Poincaré with constant `1/K_S`,
log-Sobolev with `2/K_S`, a unique infinite-volume measure, and a mass gap. The circle has `Ric = 0`, so `K_S < 0` at every
`β ≠ 0`, and this criterion never gives a circle a gap.

The discrete twin is `dobrushin_cost`, and its curvature is `(1 − α)/n`. The `1/n` is the reset of each site from its own law,
which plays the part of `Ric_G`. The influence `α` is what the action's coupling takes from it, which plays the part of
`sup ‖Hess S‖`. The cube is the case `α = 0`: lattice gauge theory of the two-element group at infinite coupling, every link
reset from Haar measure. At finite coupling for the two-element group (derived here, not in Lean), a link sits in `2(d − 1)`
plaquettes with three other links each. Flipping one of those moves the link's field by `2β`, so it moves the conditional law by
at most `tanh β` in total variation. So `α ≤ 6(d − 1)·tanh β`, and the heat bath has its gap when `6(d − 1)·tanh β < 1`, which
is `tanh β < 1/18` in four dimensions. That is the same shape as `8N(d − 1)|β| < Ric`: a strong-coupling gap, with no claim past
it.

## 3. Rings are flat and the symmetric group curves (measured)

Ollivier's curvature on an edge, `1 − W₁(m_x, m_y)`, is computed exactly for the walk uniform on `x` and its neighbours. The
transport is an assignment problem, since both measures are uniform on the same number of atoms. Receipts:
`curv.py`, `curv_output.txt`.

| Walk | Curvature per move, `(k + 1)·κ` | Gap per move |
|---|---|---|
| ring `ℤ_n` with `±1`, `n` = 7, 11, 13 | 0 | `2(1 − cos 2π/n)`, falling to zero with `n` |
| `S_n` with all `k = n(n−1)/2` transpositions, `n` = 3 to 6 | 2 at every `n` | `n` |

On `S_n` the discrete bound is met. The largest multiple below one in size is the sign character's, `−(k − 1)/(k + 1)`, which
is exactly `−(1 − κ)`: the slowest mode in size is the one that turns around every step. The coupling that reaches the bound is
a matching of moves. The edge's own transposition `t` is matched to staying, and staying to `t`, so both pairs land on the same
point. Every other transposition `s` is matched to its conjugate `t·s·t`, which lands at distance one. The mean cost is
`(k − 1)/(k + 1)`. On the ring the backward step from `x` can only be matched to the forward step from `y`, at distance three,
and the cost is exactly one. So the discrete curvature here comes from an edge whose move is its own reverse and from a matching
by conjugation. It is not non-commutativity alone: the cube's flips commute and are curved too. Ricci curvature from brackets is
the Lie group's form of this fact, not a one-for-one match.

## 4. What it gives the landmark

The fixed guess said 5a and 5b land in Lean whole. 5b's criterion and its sharp case are proved. The symmetric group's coupling
is measured and written as a derivation, not in Lean. Next is 5c: the two-level form of the criterion, where the variance of
the whole is the mean of the lower level's plus the variance of its mean (Grunewald, Otto, Villani and Westdickenberg), then the
two-dimensional case through it.

## 5. The ring's length: flat at six, a window at five (added after the read of this pull request)

The walk on a ring of `n` sites, uniform on stay, `+1` and `−1`, has curvature 1, 2/3 and 1/3 on 3, 4 and 5 sites, and 0 from
six sites up (the receipts give 1/3 at five and 0 at 7, 11 and 13). A ring is curved exactly while it closes within five steps.
The gauge theory of `ℤ_N` in four dimensions opens a window with no gap one site earlier. Creutz, Jacobs and Rebbi (Phys. Rev.
D 20, 1979, abstract read December 5) find one first-order transition for `N ≤ 4` and two transitions for `N ≥ 5`. Elitzur,
Pearson and Shigemitsu (Phys. Rev. D 19, 1979, abstract read December 5) find a massless phase like electrodynamics between the
screened and the confined phases. The two do not coincide, and they need not. Curvature is a criterion at one step, sufficient,
at strong coupling. The window is a statement under flow. The measure that turns exactly at five is the dimension of the locking
harmonic `e^(iNθ)` at the point where vortices unbind: `N²/8` against the dimension 2, so `N² > 16` (José, Kadanoff, Kirkpatrick
and Nelson, 1977, for the clock model in two dimensions, cited from training and not read at source). The ring is curved at its
own scale, and from five sites up its discreteness stops mattering under flow. So the gap is a statement on the tower, as the
plan holds.

## Owners

- Lean: `lean/HolonicsResearch/Gauge/CurvatureGap.lean`.
- Receipts: `2026-12-05_A_CHAIN_THAT_SHRINKS_EVERY_SLOPE_HAS_ITS_GAP_AND_STRONG_COUPLING_IS_THE_INFLUENCE_BELOW_ONE_receipts/`.
- Atlas: `ym.curvature-gives-the-gap`.
- Plan: landmark 5 (step 5b) of the plan for the five statements (December 5).
