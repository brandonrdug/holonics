# A prime inert in a winding's field obstructs it unless p + 1 divides the dimension, so twelve and twenty-four are the only dimensions no known prime touches

[derived; a thread of December 5, landmark 2 of the plan for the five statements; this thread orders its own steps] Status:
continues the record "Two divides every surface on the very general fourfold..." of this day, taken from dimension four to
the front. Lean: `HolonicsResearch/Hodge/InertPrimes`. Receipt: `inert.py` with its output. A law found and checked by
computation in 750 cases, with the mechanism derived and its passing half proved in outline. No proof of any case of the
Hodge conjecture is claimed.

## 1. The test in every dimension

On a very general principally polarized abelian variety of dimension `g` write `ch = Σ s_j θ_j`. Newton's identities on
the power sums `p_k = s_k Θ^k` give `c_k = n_k θ_k`, with `n_k = k! e_k` an integer polynomial in the moments. Two theorems
are read at source; their proofs were not checked:

- `2 ∣ n_k` for `2 ≤ k ≤ g − 1` (Engel–de Gaay Fortman–Schreieder, arXiv 2507.15704);
- `p ∣ n_k` for every prime `p ≤ (k + 1)/2` (Engel–Schreieder, arXiv 2606.31894, Theorem 1.1).

Both hold for every algebraic cycle. So they bind an object and every image of it under twisting and Mukai's transform.
Modulo `p` the orbit is finite, and the receipt closes it exhaustively.

## 2. The law

A rank-two winding with `Δ = 4c − a² > 0` survives every known integral obstruction in dimension `g` exactly when no prime
`p` stops it. A prime `p` stops it when all three hold:

- `p` is active: `2p ≤ g`, and `g ≥ 4` when `p = 2`;
- `p` is inert in `ℚ(√−Δ)`;
- `p + 1` does not divide `g`.

The receipt checks all 750 pairs with `4 ≤ g ≤ 18` and `Δ ≤ 100`. There is no exception.

| g | primes that bite | dies | lives (examples) |
|---|---|---|---|
| 4, 5, 8 | 2 | `Δ ≡ 3 (8)` | `i`, `Δ = 7, 8, 12, 15` |
| 6, 9 | 3 (`3 ∣ g` frees 2) | `Δ ≡ 1 (3)`: `i`, 7, 16 | the cube root `Δ = 3`, 8, 11, 12, 15 |
| 7 | 2, 3 | both | 8, 12, 15, 20, 23, 24 |
| 10, 11 | 2, 3, 5 | all three | 15, 20, 24, 36, 39 |
| 12 | none | nothing | everything |

**Why it holds.** A turn `γ` moves the point `x` to `γx` and multiplies its weight by `(cx + d)^g`. The object's Chern
polynomial is `(1 + yt)^u (1 + ȳt)^ū`, with `y = γx` and `u = (cx + d)^g`. So `n_k = Σ_i C(k, i) (u)_i (ū)_(k−i) y^i ȳ^(k−i)`,
where `(u)_i` is the falling factorial. For `k ≥ 2p − 1`, one of the two falling factorials in each term has length at least
`p`, and that is the range Engel–Schreieder give.

- If `u` is congruent to a rational integer modulo `p`, a falling factorial of length `p` vanishes modulo `p`
  (`falling_factorial_divisible`).
- At a split prime this holds at both places.
- At a ramified prime the trace carries the missing factor.
- At an inert prime, `cx + d` is a unit of `F_{p²}`, because coprime `c, d` cannot both vanish modulo `p`. Its `g`-th
  power lies in `F_p` for every turn iff `p + 1 ∣ g`, since `F_{p²}^*/F_p^*` is the norm-one circle with `p + 1` points
  (`circle_law`).
- When the power falls outside `F_p`, every factor `u − j` is a unit. The receipt finds the sum uncancelled in every case.

The obstructing half is therefore checked, not proved.

**Witness in dimension six** (`dimension_six_kills_i`): `T S T` takes `2 cos Θ` to `(0, 8, 8, 4, 0, −2, −2)`, whose fifth class
is `3920 θ₅`. Every curve on the very general sixfold has class divisible by six, so this one is excluded. `3` is inert in
`ℚ(i)` and `4 ∤ 6`.

## 3. Twelve and twenty-four

Every winding passes in dimension `g` exactly when `p + 1 ∣ g` for every active prime. For `4 ≤ g ≤ 10⁴` that holds only at
`g = 12` (circles of 3, 4, 6 points) and at `g = 24` (3, 4, 6, 8, 12) (`free_dimensions`, proved for `g ≤ 60` in Lean, the
receipt to `10⁴`). Past `24`, `p = 13` needs `14 ∣ g`, and the circles multiply faster than `g` grows. Every divisor
`d ≥ 3` of `24` is one more than a prime.

The twelve tones of the record "A winding is a remainder..." (`SL₂(ℤ)^ab = ℤ/12`) and this twelve are both twelve.
Whether one fact implies the other was not derived.

## 4. What it says for the chase

- Dimension four, the chase's fourfold, keeps `i` and loses the cube root (`Hodge/EvenClasses`).
- Dimension six, the first Weil front past fourfolds, loses `i` and keeps the cube root. There the order-three turn closes
  (`3 ∣ 6`, `Hodge/WindingRemainder`), so the climbing triple of dimension four becomes a fixed object.
- Dimension eight, the plan's front, is dimension four again for every prime that bites: 2 bites, 3 does not (`4 ∣ 8`).
- Dimensions twelve and twenty-four are free of every known integral obstruction to rank-two windings.

## Limits

- Both inputs are theorems cited at source, proofs not checked. The true divisors may be larger. Then more primes bite, and
  twelve and twenty-four would lose their freedom.
- The law is about rank-two unit-weight windings. Other weights and ranks were not swept.
- The obstructing half (no cancellation when the weight leaves `F_p`) is checked, not proved. The passing half is argued
  above; the split and ramified cases at a prime dividing `cx + d` are covered by the computation, not written out.
