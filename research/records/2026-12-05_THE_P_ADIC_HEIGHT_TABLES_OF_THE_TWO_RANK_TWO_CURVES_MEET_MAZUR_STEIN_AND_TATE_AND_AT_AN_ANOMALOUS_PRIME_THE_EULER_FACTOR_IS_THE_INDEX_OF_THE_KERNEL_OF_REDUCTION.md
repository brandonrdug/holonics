# The p-adic height tables of the two rank-two curves meet Mazur, Stein and Tate, and at an anomalous prime the Euler factor is the index of the kernel of reduction

[computed, a thread of December 5, landmark 4 of the plan for the five statements] Status: the next number of step 4d, named in
[the record of the real height table](2026-12-05_TWO_RANK_TWO_CURVES_MEET_THEIR_SECOND_DERIVATIVE_TO_TEN_PLACES_WITH_THE_WHOLE_HEIGHT_TABLE_AT_THE_REAL_PLACE_AND_RECURSIVE_MAJORITY_IS_THE_FIRST_TOWER_TO_CHASE_PAST_THE_SIGNED_BOUND.md).
Computed from scratch in exact rational arithmetic (no number-theory library); receipts: `padic_heights.py` with its output, which
checks against the published values; `rank_two_padic.py` with its output, which gives both tables; `anomalous_check.py` with its
output, for §4. Nothing here is in Lean.

## 1. The method, read at source

Mazur, Stein and Tate ("Computation of p-adic heights and log convergence", Documenta Math. Extra Volume Coates, 2006, read at
source December 5) give the height at a good ordinary `p` as `h_p(P) = (1/p)·log_p(σ_p(P)/d(P))` for a point `P` that reduces to
the identity at `p` and lies on the identity component at every bad prime, with `d(P)²` the denominator of `x(P)` and
`h_p(m·P) = m²·h_p(P)` for the rest. The `p`-adic sigma function is fixed by `(log σ)'' = −x − c` in the formal logarithm, with
`c = b₂/12 − E₂(E, ω)/12`. The one non-formal input is `E₂`, the value of the weight-two Eisenstein series on the curve: it is
`−12·a/b` where `Frob^n(η) = a·ω + b·η` for large `n`, `ω = dx/(2y)`, `η = x·dx/(2y)`, with Frobenius computed by Kedlaya's
reduction in Monsky–Washnitzer cohomology. Here `E₂` is computed on the short model `y² = x³ − 27c₄x − 54c₆` and divided by 36,
since that model's differential is one sixth of the curve's.

## 2. The checks

- **Their example.** For `37a1` at `p = 5`, `P = (0, 0)`: computed `h₅(P) = 2 + 4·5 + 5² + 2·5³ + 2·5⁴ + 3·5⁵ + 2·5⁶ + O(5⁷)`;
  their paper prints `2 + 4·5 + 5² + 2·5³ + 2·5⁴ + ⋯`.
- **Their regulators.** For `389a1` they print `Reg₅ = 1 + 2·5 + 2·5² + 4·5³ + 3·5⁴ + 4·5⁵ + 3·5⁶ + O(5⁷)` and
  `Reg₇ = 6 + 3·7² + 2·7³ + 6·7⁴ + 7⁵ + 2·7⁶ + O(7⁷)`. Both are met to every printed digit by the determinant of the pairing
  `⟨P, Q⟩ = h_p(P + Q) − h_p(P) − h_p(Q)`, so `⟨P, P⟩ = 2·h_p(P)`. That is their normalization, read off the match.
- **Bilinearity.** `⟨P₁, P₂⟩` computed from `P₁ + P₂` and again from `P₁ − P₂` (different multiples, different denominators)
  agrees to the working precision, and the parallelogram law and `h(2P₁) = 4·h(P₁)` hold to 20 or more places, on both curves at
  both primes (for 433a1 at 5 the second is the same computation, since `5·(2P₁) = 10·P₁`).

## 3. The tables

`P₁, P₂` are the generators of the real table: `(−1, 1), (0, 0)` on 389a1 and `(0, 1), (−1, 1)` on 433a1. `m` is the multiple of
`P₁` and of `P₂` that lands in the formal group, their order in `E(𝔽_p)`; here it is `#E(𝔽_p)` itself.

| | `a_p` | `⟨P₁, P₁⟩` | `⟨P₂, P₂⟩` | `⟨P₁, P₂⟩` | `Reg_p` |
|---|---|---|---|---|---|
| 389a1, `p = 5` (`m = 9`) | −3 | `2 + 2·5 + 4·5² + 3·5³ + ⋯` | `3·5² + 5³ + 5⁵ + ⋯` | `2 + 3·5 + 3·5² + 3·5³ + ⋯` | `1 + 2·5 + 2·5² + 4·5³ + ⋯` |
| 389a1, `p = 7` (`m = 13`) | −5 | `6·7 + 3·7² + 7³ + ⋯` | `2 + 6·7 + 7² + 2·7³ + ⋯` | `1 + 2·7 + 4·7² + 6·7³ + ⋯` | `6 + 3·7² + 2·7³ + ⋯` |
| 433a1, `p = 5` (`m = 10`) | −4 | `5⁻² + 5 + 4·5² + ⋯` | `4·5⁻² + 4·5⁻¹ + 1 + 2·5 + ⋯` | `2·5⁻² + 5⁻¹ + 2 + 5 + ⋯` | `2·5⁻² + 5⁻¹ + 3·5 + 3·5³ + ⋯` |
| 433a1, `p = 7` (`m = 11`) | −3 | `1 + 3·7 + 3·7² + 2·7³ + ⋯` | `3 + 4·7 + 6·7² + 3·7³ + ⋯` | `2 + 6·7 + 2·7³ + 7⁴ + ⋯` | `6 + 2·7 + 3·7² + 7³ + ⋯` |

The full expansions (seven places, five for 433a1 at 5) are in `rank_two_padic_output.txt`. Every `p` here is ordinary, and every
regulator is nonzero: the `p`-adic pairing is non-degenerate in all four cases, as Schneider's conjecture asks (cited from
training). The 389a1 regulators and the `37a1` height are theirs; the 433a1 table is computed here and checked only by the
internal laws of §2.

## 4. The anomalous prime: the Euler factor is the index of the kernel of reduction

433a1 at 5 is anomalous: `a₅ = −4 ≡ 1 (mod 5)`, so `#E(𝔽₅) = 10` and 5 divides the multiple `m`. A height read in the formal group
is a 5-adic integer (the logarithm of a unit is divisible by 5, and the factor `1/5` takes that back), but `h₅(P) = h₅(10·P)/100`
divides by `5²`. **Every entry starts at `5⁻²`, and so does the regulator: its `5⁻⁴` and `5⁻³` terms cancel.**

The cancellation is a lattice statement. Reduce the points into the 5-part of `E(𝔽₅)`, a cyclic group of order 5: `P₁ ↦ 1`,
`P₂ ↦ 2` (receipt `anomalous_check.py`). The kernel `Λ'` has index 5 in the lattice `Λ` of rational points, and every point of
`Λ'` lands in the formal group at a multiple prime to 5: `P' = P₂ − 2·P₁ = (13/9, −77/27)` has `m = 2` and
`⟨P', P'⟩ = 3 + 3·5² + ⋯`, a 5-adic integer, and `⟨P₁, P'⟩` starts at `5⁻¹`. So the pairing is integral on `Λ'`,
`Reg(Λ) = Reg(Λ')/[Λ : Λ']²`, and `Reg(Λ)` can lose at most two places, here exactly two.

In general, at a good ordinary `p` with `k = v_p(#E(𝔽_p))`: the `p`-part of `E(𝔽_p)` is cyclic of order `p^k` (the reduction is
ordinary), so the kernel of reduction to it has index at most `p^k`, and `v_p(Reg_p) ≥ −2k`. The unit root `α` of Frobenius has
`#E(𝔽_p) = (1 − α)(1 − p/α)` with the second factor a unit, so `v_p(1 − 1/α) = k`: here `α ≡ 110441 (mod 5⁸)` and `α − 1` has
valuation exactly one. In the `p`-adic conjecture of Mazur, Tate and Teitelbaum the regulator stands beside the Euler factor
`(1 − 1/α)²` (cited from training), of valuation `2k`. **The Euler factor is the square of the largest index the reduction can
cut, so the product of the two is always integral,** given the pairing is integral on the kernel (measured here; Mazur and Tate's
integrality of the sigma function, cited from training). At 433a1 and 5 the bound is met and the product is a unit, as in the
three cases with `m` prime to `p` (389a1 at 5 and 7, 433a1 at 7), whose regulators are units.

The bound is sharp only where the reduction cuts the whole `p`-part: the regulator loses `2·j` places for the index `p^j` that
the reduction of `E(ℚ)` actually cuts, and `j` can be less than `k`. The agreement of `(1 − 1/α)²` with `#E(𝔽_p)²` is known on the
algebraic side of the conjecture, where the leading term of the Selmer group's characteristic series carries `#E(𝔽_p)²`
(Schneider, "p-adic height pairings II", 1985; Perrin-Riou, 1993; both cited from training, from the read of this pull request).
What this record adds is the lattice reading only: the factor is the square of the index the reduction cuts, shown on a curve
where the cut is the whole 5-part. (Added after the read of the pull request.)

## 5. What it says for step 4d

The same two points now have four height tables besides the real one: two primes on each curve. The real table sits at the real
place in the model's normalization; the `p`-adic one is computed through `m·P`, whose denominators bring every prime of `d(m·P)`
back into `log_p d`, so this computation does not split the `p`-adic entry by places. The statement that the off-diagonal
`p`-adic entry sits wholly at `p` (the record of the real table, from Coleman and Gross's local heights, cited from training) needs
the local height at `p` of `P₁` and `P₂` themselves, which lie outside the formal group; that is Coleman integration, not built.

The next number of 4d is the second derivative of the `p`-adic L-function at 5 and 7 against these regulators. It needs the plus
modular symbol of 389a1 at `a/5ⁿ`, from the 390 Manin symbols of `Γ₀(389)` and the Hecke eigenvector of 389a in the plus quotient.

## 6. How it was computed

Rationals are kept exactly to 70 `p`-adic places beside their `p`-power denominators. Kedlaya's expansion runs to 20 terms, then
reduces `N·dx/y^(2s+1)` by `N = U·Q + V·Q'` down to `s = 0` and `x^m·dx/y` down to `m ≤ 1`; Frobenius is iterated 14 times on `η`.
The sigma series comes from the formal group (`w(t)` by iteration, `x = t/w`, the formal logarithm `z(t)`), integrated twice and
exponentiated to 40 terms; the code asserts that `1/z² − x` has no pole (its `t⁻²` and `t⁻¹` coefficients vanish). The logarithm is Iwasawa's (`log_p p = 0`), through `w^(p−1)`. Run time: a few seconds for everything.
