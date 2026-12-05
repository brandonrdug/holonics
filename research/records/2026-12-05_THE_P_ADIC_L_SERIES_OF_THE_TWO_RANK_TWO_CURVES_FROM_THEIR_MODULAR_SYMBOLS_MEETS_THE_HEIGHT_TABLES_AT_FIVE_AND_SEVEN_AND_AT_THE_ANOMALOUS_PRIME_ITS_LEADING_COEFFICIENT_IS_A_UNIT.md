# The p-adic L-series of the two rank-two curves, from their modular symbols, meets the height tables at five and seven, and at the anomalous prime its leading coefficient is a unit

[measured: exact modular symbols, numerical period integrals to twelve places, p-adic Riemann sums; a thread of December 5,
landmark 4d of the plan for the five statements] Status: the last item of landmark 4d. The p-adic height tables of 389a1 and
433a1 at 5 and 7 were computed from scratch in the record of the same day
(`2026-12-05_THE_P_ADIC_HEIGHT_TABLES_OF_THE_TWO_RANK_TWO_CURVES_…`). Here the other side of the p-adic Birch and
Swinnerton-Dyer formula is computed: the p-adic L-series, built from the curves' plus modular symbols. Receipt:
`lp_series.py` with its output; pure Python, 11 seconds. Read at source: Stein and Wuthrich's description of the p-adic
L-series, the measure and the formula of Mazur, Tate and Teitelbaum, in the version of their paper at wstein.org (2007 talk
copy, §§3–5). The formula is a conjecture (MTT 1986). This is a numerical check of a known kind: Mazur, Stein and Tate checked
389a1 this way. Nothing here proves it.

## 1. What was built

- **Modular symbols for `Γ₀(389)` and `Γ₀(433)`, exact over `ℚ`.** There are `N + 1` Manin symbols `(c : d)`, with the
  two-term relations, the three-term relation and the plus quotient. The plus quotient has dimension 33 and 36, which is the
  genus plus one in each case. The curve's functional is the left eigenvector of `T₂` (Merel's matrices) for `a₂`. Its
  eigenspace has dimension one, and the functional is checked against `T₃, T₅, T₇, T₁₁, T₁₃` with eigenvalues `a_p` from point
  counts. All pass.
- **Scale.** The functional is normalized by period integrals at seven cusps. Each integral is computed along two different
  paths, through `γ ∈ Γ₀(N)` with `γ(0) = r` and the Fricke involution with `ε_N = −1`, and the two agree to twelve places.
  The symbol is normalized so that `[0]⁺ = L(E, 1)/Ω_E`, where `Ω_E = ∫_(E(ℝ)) |ω|` comes from the real-table record. With that
  normalization `[r]⁺` is exactly the functional on both curves (`c = 1`). The values: `[1/5]⁺ = 1`, `[2/5]⁺ = −1`,
  `[1/11]⁺ = 1/2` on 389a1, and `[3/7]⁺ = −1/2`, `[1/11]⁺ = 1/2` on 433a1.
  - One convention point. Stein–Wuthrich write `λ⁺(r) = πi(∫_r^(i∞) f + ∫_(−r)^(i∞) f)`, and that has the opposite sign to their
    `[0]⁺ = L(E, 1)/Ω_E`. Here `[0]⁺ = L(E, 1)/Ω_E` is kept, because that is the interpolation the formula is built on.
- **The series.** `μ(a + pⁿℤ_p) = α^(−n)[a/pⁿ]⁺ − α^(−n−1)[a/p^(n−1)]⁺`, with `α` the unit root of `x² − a_p x + p` (Hensel, to
  `p⁴⁰`). The series is `L_p(T) ≈ Σ_(j < p^(n−1), b < p) μ(ω(b)(1 + p)^j + pⁿℤ_p)·(1 + T)^j`, with `ω` the Teichmüller lift. It
  is computed at levels `n = 2` to 7 at `p = 5`, and `n = 2` to 6 at `p = 7`.

## 2. What it shows

**Double zero.** The constant term is zero at every level. The `T` coefficient has valuation rising with the level, reaching
6 at the top level on both curves at `p = 5`. The `T²` coefficient is a unit, stable from level to level.

**The formula holds to the precision computed.** With `Sha`, the Tamagawa numbers and the torsion all 1, MTT predict that the
`T²` coefficient equals `(1 − 1/α)²·Reg_p/log_p(1 + p)²`. Here `Reg_p` is the regulator of `h(P + Q) − h(P) − h(Q)`, with
`h = log_p(σ_p/d)` (Stein–Wuthrich's normalization). The height-table record used `h_MST = (1/p)·log_p(σ_p/d)`, which in rank two
is `p²` times smaller. The measured ratio of the two sides:

| Curve, prime | `a_p` | ratio | agreement |
|---|---|---|---|
| 389a1, 5 | −3 | `1 + 3·5⁶ + O(5⁷)` | `5⁶` |
| 389a1, 7 | −5 | `1 + 4·7⁵ + O(7⁷)` | `7⁵` |
| 433a1, 5 (anomalous) | −4 | `1 + O(5⁷)` | all seven digits of `Reg_p` |
| 433a1, 7 | −3 | `1 + 2·7⁵ + O(7⁷)` | `7⁵` |

At 433a1 and 5 the agreement past `5⁵` is more than the level-to-level stability of the series promises: levels 6 and 7 differ
at `5⁵`. The other rows agree to the stability of the series.

**At the anomalous prime the leading coefficient is a unit.** There `(1 − 1/α)²` has valuation 2 and `Reg_p` (MST
normalization) has valuation `−2`. The product with `p²/log_p(1 + p)²` is a unit, and the series' `T²` coefficient is a unit
too, `3 + 5 + …`. The height-table record read the same equality from the lattice side: the kernel of reduction to the
`p`-part of `E(𝔽_p)` has integral heights, so `v(Reg_p) ≥ −2·v(#E(𝔽_p)) = −v((1 − 1/α)²)`. Here the bound is met, and the
analytic side lands exactly on it.

## 3. What it gives the landmark

Landmark 4d's rank-two pair is now complete at three places. At the real place, `L''(1)/2 = Ω·Reg` to ten places (the real-table
record). At 5 and 7, the p-adic height tables and the p-adic L-series agree, as above. The two sides were built separately in
one day, without a library: the analytic side from Manin symbols and the arithmetic side from Kedlaya's `E₂` and the formal
group. The anomalous prime is where the two sides hand the same factor `p²` back and forth: the Euler factor `(1 − 1/α)²` on one
side, the index of the kernel of reduction on the other.

Limits: the formula of MTT is conjectural, and this is evidence at finite precision. The 389a1 case at 5 was checked by Mazur,
Stein and Tate. The 433a1 rows are not compared with a published table here. The scale of the symbols is fixed numerically,
though the ratio is the integer 1 to twelve places on seven cusps. The Manin constant is taken as 1.
