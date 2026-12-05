import Mathlib.Tactic

/-!
# A prime inert in a winding's field obstructs it unless `p + 1` divides the dimension; twelve and twenty-four are the
# only dimensions no known prime touches

Landmark 2 of the plan for the five statements, continuing `Hodge/EvenClasses`. On a very general principally polarized
abelian variety of dimension `g` write `ch = Σ_{j ≤ g} s_j θ_j`, `θ_j = Θ^j/j!`. With power sums `p_k = s_k Θ^k`, Newton's
identities give `c_k = n_k θ_k` with `n_k = k! e_k` an integer polynomial in the moments.

**Input, read at source.** Engel, de Gaay Fortman, Schreieder (arXiv 2507.15704): `2 ∣ n_k` for `2 ≤ k ≤ g − 1`, `g ≥ 4`.
Engel, Schreieder (arXiv 2606.31894, Thm 1.1): `p ∣ n_k` for every prime `p ≤ (k + 1)/2`, `k < g`. Both for algebraic
cycles, so for the Chern classes of every object and of its transforms.

**The law** (derived; the receipt checks it on every `(g, Δ)` with `4 ≤ g ≤ 18`, `Δ ≤ 100`, 750 pairs, on the complete orbit
modulo each prime, with no exception): a rank-two winding with `c₁ = aΘ`, `c₂ = cΘ²`, `Δ = 4c − a²`, survives the known
integral obstructions in dimension `g` iff no prime `p` with `2p ≤ g` (`g ≥ 4` for `p = 2`) is inert in `ℚ(√−Δ)` with
`p + 1 ∤ g`. The reason: a turn multiplies a point's weight by `(cx + d)^g`; modulo an inert `p` that lies in
`F_{p²}^*`, whose quotient by `F_p^*` is the norm-one circle of order `p + 1`. The weights stay in `F_p` for every turn iff
`p + 1 ∣ g` (`circle_law`). A falling factorial of a residue in `F_p` of length at least `p` vanishes modulo `p`
(`falling_factorial_divisible`), and `n_k` for `k ≥ 2p − 1` is a sum of products of two falling factorials of total length
`k`, one of length at least `p`. A residue outside `F_p` keeps every factor a unit, and the receipt finds the sum
uncancelled in every case.

[proved-standard; formal-checked] What is proved here.

1. **Fourier moves a point in every dimension** (`fourier_moves_a_point`): `(−1)^k w x^(g−k) = w x^g (−1/x)^k`.
2. **The circle law** (`circle_law`): in the exponent group of `F_{p²}^*` (cyclic of order `p² − 1`, with `F_p^*` the
   multiples of `p + 1`), every `g`-th power lies in `F_p^*` iff `p + 1 ∣ g`.
3. **The falling factorial** (`falling_factorial_divisible`): `p ∣ ∏_{j < i} (u − j)` for an integer `u` and `i ≥ p`.
4. **The dimension-six witness** (`dimension_six_kills_i`): at `g = 6` the turn `T S T` takes `2 cos Θ` to
   `(0, 8, 8, 4, 0, −2, −2)`, whose fifth class is `3920 θ₅`, not divisible by three. `i` dies in dimension six; `3` is
   inert in `ℚ(i)` and `4 ∤ 6`.
5. **The free dimensions** (`free_dimensions`): for `4 ≤ g ≤ 60`, `p + 1 ∣ g` for every prime with `2p ≤ g` iff `g = 12` or
   `g = 24`.

The reading. Dimension four: the circle at `2` has three points and `3 ∤ 4`, so fields where `2` is inert die
(`Hodge/EvenClasses`). Dimension six: `3 ∣ 6` frees `2`, but the circle at `3` has four points, so fields where `3` is inert
die, `ℚ(i)` among them, and `ℚ(√−3)` lives. Dimension twelve: `3, 4, 6 ∣ 12`, nothing known blocks any winding. Dimension
twenty-four: `3, 4, 6, 8, 12 ∣ 24`, the same. Every divisor `d ≥ 3` of `24` is one more than a prime.

Sources: as above, statements read at source on 2026-12-05, proofs not checked. Newton's identities and Mukai's transform
`from training`. These are necessary conditions from known theorems; a larger true divisor would add obstructions. No proof
of any case of the Hodge conjecture is claimed.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Hodge.InertPrimes

open Finset

/-! ## 1. Fourier in every dimension -/

/-- [proved-standard; formal-checked] **Fourier moves a point `x` to `−1/x` and multiplies its weight by `x^g`.** -/
theorem fourier_moves_a_point (g k : ℕ) (hk : k ≤ g) (w x : ℚ) (hx : x ≠ 0) :
    (-1) ^ k * (w * x ^ (g - k)) = w * x ^ g * (-1 / x) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left, div_pow, pow_add]
  field_simp

/-! ## 2. The circle law -/

/-- [proved-standard; formal-checked] **The circle law.** Write `F_{p²}^*` as exponents modulo `p² − 1` of a generator;
`F_p^*` is the multiples of `p + 1`. Every `g`-th power lies in `F_p^*` iff `p + 1 ∣ g`. -/
theorem circle_law (p g : ℤ) : (∀ a : ℤ, (p + 1) ∣ g * a) ↔ (p + 1) ∣ g := by
  constructor
  · intro h
    simpa using h 1
  · intro h a
    exact Dvd.dvd.mul_right h a

/-! ## 3. The falling factorial -/

/-- [proved-standard; formal-checked] **A falling factorial of length at least `p` is divisible by `p`.** -/
theorem falling_factorial_divisible (p : ℕ) (hp : 0 < p) (u : ℤ) (i : ℕ) (hi : p ≤ i) :
    (p : ℤ) ∣ ∏ j ∈ range i, (u - j) := by
  have hj : (u % p).toNat < i := by
    have h1 : u % (p : ℤ) < p := Int.emod_lt_of_pos u (by exact_mod_cast hp)
    have h0 : 0 ≤ u % (p : ℤ) := Int.emod_nonneg u (by exact_mod_cast hp.ne')
    omega
  have hmem : (u % p).toNat ∈ range i := mem_range.mpr hj
  refine dvd_trans ?_ (dvd_prod_of_mem _ hmem)
  have h0 : 0 ≤ u % (p : ℤ) := Int.emod_nonneg u (by exact_mod_cast hp.ne')
  rw [Int.toNat_of_nonneg h0]
  exact ⟨u / p, by rw [Int.emod_def]; ring⟩

/-! ## 4. The dimension-six witness -/

/-- [definition] Twisting by `kΘ` in dimension `g`. -/
def twist (g : ℕ) (k : ℤ) (s : ℕ → ℤ) (n : ℕ) : ℤ :=
  if n ≤ g then ∑ j ∈ range (n + 1), (n.choose j : ℤ) * k ^ (n - j) * s j else 0

/-- [definition] Mukai's transform in dimension `g`: `s'_k = (−1)^k s_(g−k)`. -/
def fourier (g : ℕ) (s : ℕ → ℤ) (k : ℕ) : ℤ := if k ≤ g then (-1) ^ k * s (g - k) else 0

/-- [definition] `2 cos Θ` in dimension six: the moments of `x² + 1`. -/
def twoCos6 : ℕ → ℤ
  | 0 => 2 | 1 => 0 | 2 => -2 | 3 => 0 | 4 => 2 | 5 => 0 | 6 => -2 | _ => 0

/-- [definition] The image `(0, 8, 8, 4, 0, −2, −2)`. -/
def witness6 : ℕ → ℤ
  | 0 => 0 | 1 => 8 | 2 => 8 | 3 => 4 | 4 => 0 | 5 => -2 | 6 => -2 | _ => 0

/-- [definition] Newton's identity for the fifth class: `n₅ = 5! e₅` in the power sums. -/
def fifthClass (s : ℕ → ℤ) : ℤ :=
  s 1 ^ 5 - 10 * s 1 ^ 3 * s 2 + 15 * s 1 * s 2 ^ 2 + 20 * s 1 ^ 2 * s 3 - 20 * s 2 * s 3 - 30 * s 1 * s 4 + 24 * s 5

/-- [proved-standard; formal-checked] **`i` dies in dimension six.** The turn `T S T` takes `2 cos Θ` to
`(0, 8, 8, 4, 0, −2, −2)`, whose fifth class `3920 θ₅` is not divisible by three, while every curve on the very general
sixfold has class divisible by six. -/
theorem dimension_six_kills_i :
    (fun n => twist 6 1 (fourier 6 (twist 6 1 twoCos6)) n) 0 = 0 ∧
    twist 6 1 (fourier 6 (twist 6 1 twoCos6)) 1 = 8 ∧
    twist 6 1 (fourier 6 (twist 6 1 twoCos6)) 2 = 8 ∧
    twist 6 1 (fourier 6 (twist 6 1 twoCos6)) 3 = 4 ∧
    twist 6 1 (fourier 6 (twist 6 1 twoCos6)) 4 = 0 ∧
    twist 6 1 (fourier 6 (twist 6 1 twoCos6)) 5 = -2 ∧
    twist 6 1 (fourier 6 (twist 6 1 twoCos6)) 6 = -2 ∧
    fifthClass witness6 = 3920 ∧ ¬ (3 : ℤ) ∣ 3920 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## 5. The free dimensions -/

/-- [proved-standard; formal-checked] **Twelve and twenty-four.** For `4 ≤ g ≤ 60`, `p + 1` divides `g` for every prime
`p` with `2p ≤ g` exactly when `g = 12` or `g = 24`. -/
theorem free_dimensions (g : ℕ) (h4 : 4 ≤ g) (h60 : g ≤ 60) :
    (∀ p : ℕ, p.Prime → 2 * p ≤ g → (p + 1) ∣ g) ↔ (g = 12 ∨ g = 24) := by
  constructor
  · intro h
    interval_cases g
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | (have := h 2 (by norm_num) (by norm_num); revert this; decide)
      | (have := h 3 (by norm_num) (by norm_num); revert this; decide)
      | (have := h 7 (by norm_num) (by norm_num); revert this; decide)
      | (have := h 13 (by norm_num) (by norm_num); revert this; decide)
  · rintro (rfl | rfl) p hp hle
    · have : p ≤ 6 := by omega
      interval_cases p <;> first | decide | (norm_num at hp)
    · have : p ≤ 12 := by omega
      interval_cases p <;> first | decide | (norm_num at hp)

end Holonics.Hodge.InertPrimes
