import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
import HolonicsResearch.Geometry.Crystallographic

/-!
# Conics in lattices: counts of counts lie under a hyperbola, the integer swings that close do so by the twelfth step, and a cell's shape picks the primes it carries

[proved-standard] Source: the record of December 5 on conics in lattices
(`research/records/2026-12-05_A_COUNT_OF_COUNTS_IS_THE_LATTICE_UNDER_A_HYPERBOLA_ITS_LOGARITHM_IS_THE_BOOSTS_TIME_AND_A_CELLS_SHAPE_PICKS_THE_PRIMES_IT_CARRIES.md`),
beside `Geometry/AxesAndShells` (where `24` and the dilation shells come from).

What is proved.

1. **Counts of counts are the lattice under a hyperbola** (`counts_of_counts_under_the_hyperbola`): the number of divisors summed
   over `n ≤ N` equals `Σ_{d ≤ N} ⌊N/d⌋`, the number of lattice points `(d, e)` with `d·e ≤ N`. A count (the divisors of `n`)
   is the set of lattice points on the hyperbola `d·e = n`; the count of counts is the set under it.
2. **The joint is counted twice** (`hyperbola_joint`): with `s² ≤ N < (s + 1)²`,
   `Σ_{d ≤ N} ⌊N/d⌋ + s² = 2·Σ_{d ≤ s} ⌊N/d⌋`. The region under the hyperbola is the union of the strip `d ≤ s` and the strip
   `e ≤ s`; they meet in the `s × s` square, which both strips count (Dirichlet's hyperbola method).
3. **The three integer swings, read by the trace**, are recovered from `Geometry/Crystallographic` (the atlas row
   `winding.crystallographic-restriction`): trace `0, ±1` a turn, trace `±2` a shear that returns only at rest, `|trace| > 2` a
   boost whose counts grow and never return.
4. **Every integer swing that closes does so by the twelfth step** (`closing_swing_closes_by_twelve`): if `Mⁿ = 1` for some
   `n ≥ 1` then `M¹² = 1`, with `12 = lcm(4, 6)`, the square cell's quarter turn and the hexagonal cell's sixth turn.
5. **A cell's shape picks the primes its conic carries** (`square_cell_splits`, `square_cell_carries_no_inert_prime`,
   `hexagonal_cell_carries_no_inert_prime`): `x² + y² = p` has a solution for a prime `p ≢ 3 (mod 4)` and none for
   `p ≡ 3 (mod 4)`; `x² + xy + y² = p` has none for `p ≡ 2 (mod 3)`.
6. **Discriminant −23 has a symmetric cell and a chiral pair** (`cells_share_discriminant`, `mirror_swaps_hand`,
   `mirror_reverses_orientation`, `chiral_cell_misses_one`, `symmetric_and_chiral_are_different_crystals`): `x² + xy + 6y²`
   and `2x² ± xy + 3y²` all have discriminant `−23`; the mirror `(x, y) ↦ (x, −y)`, of determinant `−1`, carries one chiral
   cell to the other; the symmetric cell carries `1` and the chiral cells never do.
7. **The boost's time is the area under the hyperbola** (`area_under_the_hyperbola`, `boost_slides_the_area`,
   `boost_keeps_area`, `pell_boost`, `pell_boost_is_a_boost`): `∫₁ˣ dt/t = log x`; the boost `(u, v) ↦ (λu, v/λ)` has
   determinant one and slides every arc of area under `uv = 1` along it unchanged; `(x, y) ↦ (3x + 4y, 2x + 3y)` keeps
   `x² − 2y²`, with determinant one and trace six, so no power of it returns (`Crystallographic.trace_sq_le`).

Sources, `from training`: Dirichlet's hyperbola method; Fermat's two squares (Mathlib's
`Nat.Prime.sq_add_sq`); the forms of discriminant `−23` and their class group of order three; Gregory of Saint-Vincent's
area under the hyperbola. The rest is written here.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Geometry.ConicsInLattices

open Finset

/-! ## 1–2. Counts of counts under the hyperbola, and the joint -/

/-- [proved-standard] **Counts of counts are the lattice under a hyperbola:** `Σ_{n ≤ N} d(n) = Σ_{d ≤ N} ⌊N/d⌋`. -/
theorem counts_of_counts_under_the_hyperbola (N : ℕ) :
    ∑ n ∈ Icc 1 N, (Nat.divisors n).card = ∑ d ∈ Icc 1 N, N / d := by
  have h1 : ∀ n ∈ Icc 1 N, (Nat.divisors n).card = ∑ d ∈ Icc 1 N, if d ∣ n then 1 else 0 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    congr 1
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hn.2⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, by omega⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  have hI : Icc 1 N = Ioc 0 N := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hI, Nat.Ioc_filter_dvd_card_eq_div]

/-- The lattice points of a row under the hyperbola: `#{e ∈ [1, N] : a·e ≤ N} = ⌊N/a⌋`. -/
theorem row_under_the_hyperbola (N a : ℕ) (ha : 1 ≤ a) :
    ((Icc 1 N).filter (fun e => a * e ≤ N)).card = N / a := by
  have h : (Icc 1 N).filter (fun e => a * e ≤ N) = Icc 1 (N / a) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨he1, _⟩, hae⟩
      exact ⟨he1, (Nat.le_div_iff_mul_le ha).2 (by rw [mul_comm]; exact hae)⟩
    · rintro ⟨he1, he⟩
      have hm := (Nat.le_div_iff_mul_le ha).1 he
      exact ⟨⟨he1, le_trans he (Nat.div_le_self _ _)⟩, by rw [mul_comm]; exact hm⟩
  rw [h, Nat.card_Icc]
  simp

/-- The lattice points under the hyperbola whose first coordinate lies in `S ⊆ [1, N]` number `Σ_{a ∈ S} ⌊N/a⌋`. -/
theorem strip_under_the_hyperbola (N : ℕ) (S : Finset ℕ) (hS : ∀ a ∈ S, 1 ≤ a) :
    ((S ×ˢ Icc 1 N).filter (fun p => p.1 * p.2 ≤ N)).card = ∑ a ∈ S, N / a := by
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← row_under_the_hyperbola N a (hS a ha), Finset.card_filter]

/-- [proved-standard] **The joint is counted twice** (Dirichlet's hyperbola method): with `s² ≤ N < (s + 1)²`,
`Σ_{d ≤ N} ⌊N/d⌋ + s² = 2·Σ_{d ≤ s} ⌊N/d⌋`. -/
theorem hyperbola_joint (N s : ℕ) (hs : s * s ≤ N) (hs' : N < (s + 1) * (s + 1)) :
    ∑ d ∈ Icc 1 N, N / d + s * s = 2 * ∑ d ∈ Icc 1 s, N / d := by
  have hsN : s ≤ N := le_trans (Nat.le_mul_self s) hs
  set P := ((Icc 1 N ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)) with hP
  set A := ((Icc 1 s ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)) with hA
  set B := A.image Prod.swap with hB
  have hcardP : P.card = ∑ d ∈ Icc 1 N, N / d :=
    strip_under_the_hyperbola N _ (fun a ha => (Finset.mem_Icc.1 ha).1)
  have hcardA : A.card = ∑ d ∈ Icc 1 s, N / d :=
    strip_under_the_hyperbola N _ (fun a ha => (Finset.mem_Icc.1 ha).1)
  have hcardB : B.card = A.card := Finset.card_image_of_injective _ Prod.swap_injective
  have hmemB : ∀ p : ℕ × ℕ, p ∈ B ↔ (1 ≤ p.1 ∧ p.1 ≤ N) ∧ (1 ≤ p.2 ∧ p.2 ≤ s) ∧ p.1 * p.2 ≤ N := by
    rintro ⟨a, b⟩
    simp only [hB, hA, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨x, y, ⟨⟨hx, hy⟩, hxy⟩, rfl, rfl⟩
      exact ⟨hy, hx, by rw [mul_comm]; exact hxy⟩
    · rintro ⟨ha, hb, hab⟩
      exact ⟨b, a, ⟨⟨hb, ha⟩, by rw [mul_comm]; exact hab⟩, rfl, rfl⟩
  have hunion : A ∪ B = P := by
    ext ⟨a, b⟩
    rw [Finset.mem_union, hmemB]
    simp only [hA, hP, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro (⟨⟨⟨ha1, ha2⟩, hb1, hb2⟩, hab⟩ | ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, hab⟩)
      · exact ⟨⟨⟨ha1, le_trans ha2 hsN⟩, hb1, hb2⟩, hab⟩
      · exact ⟨⟨⟨ha1, ha2⟩, hb1, le_trans hb2 hsN⟩, hab⟩
    · rintro ⟨⟨⟨ha1, ha2⟩, hb1, hb2⟩, hab⟩
      by_cases has : a ≤ s
      · exact Or.inl ⟨⟨⟨ha1, has⟩, hb1, hb2⟩, hab⟩
      · by_cases hbs : b ≤ s
        · exact Or.inr ⟨⟨ha1, ha2⟩, ⟨hb1, hbs⟩, hab⟩
        · exfalso
          have h1 : s + 1 ≤ a := by omega
          have h2 : s + 1 ≤ b := by omega
          have := Nat.mul_le_mul h1 h2
          omega
  have hinter : A ∩ B = Icc 1 s ×ˢ Icc 1 s := by
    ext ⟨a, b⟩
    rw [Finset.mem_inter, hmemB]
    simp only [hA, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨ha, _⟩, _⟩, _, hb, _⟩
      exact ⟨ha, hb⟩
    · rintro ⟨⟨ha1, ha2⟩, hb1, hb2⟩
      have hab : a * b ≤ N := le_trans (Nat.mul_le_mul ha2 hb2) hs
      exact ⟨⟨⟨⟨ha1, ha2⟩, hb1, le_trans hb2 hsN⟩, hab⟩, ⟨ha1, le_trans ha2 hsN⟩, ⟨hb1, hb2⟩, hab⟩
  have key := Finset.card_union_add_card_inter A B
  rw [hunion, hinter, Finset.card_product, Nat.card_Icc, hcardB] at key
  rw [← hcardP, ← hcardA]
  have : s + 1 - 1 = s := by omega
  rw [this] at key
  omega

/-! ## 3–4. The integer swings, recovered from `Geometry/Crystallographic`, and the twelve they share -/

/-- [proved-standard] **Every integer swing that closes does so by the twelfth step:** `Mⁿ = 1` for some `n ≥ 1` gives
`M¹² = 1`. From `Crystallographic.pow_four_or_pow_six` (turns of order `1, 2, 3, 4, 6`; boosts never return, shears only at
rest); `12 = lcm(4, 6)`, the square cell's quarter turn with the hexagonal cell's sixth turn. -/
theorem closing_swing_closes_by_twelve (M : Matrix (Fin 2) (Fin 2) ℤ) (n : ℕ) (hn : 0 < n) (h : M ^ n = 1) :
    M ^ 12 = 1 := by
  rcases Holonics.Geometry.Crystallographic.pow_four_or_pow_six M hn h with h4 | h6
  · rw [show (12 : ℕ) = 4 * 3 from rfl, pow_mul, h4, one_pow]
  · rw [show (12 : ℕ) = 6 * 2 from rfl, pow_mul, h6, one_pow]

/-! ## 5–6. A cell's shape picks the primes its conic carries -/

/-- [proved-standard] **The square cell splits `p ≢ 3 (mod 4)`:** `x² + y² = p` has a solution (Fermat; Mathlib). -/
theorem square_cell_splits (p : ℕ) [Fact p.Prime] (hp : p % 4 ≠ 3) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p :=
  Nat.Prime.sq_add_sq hp

/-- [proved-standard] **The square cell carries no prime `p ≡ 3 (mod 4)`.** -/
theorem square_cell_carries_no_inert_prime (p : ℕ) (hp : p % 4 = 3) (a b : ℤ) : a ^ 2 + b ^ 2 ≠ (p : ℤ) := by
  intro h
  have key : ∀ x y : ZMod 4, x ^ 2 + y ^ 2 ≠ 3 := by decide
  apply key (a : ZMod 4) (b : ZMod 4)
  have h' := congrArg (fun z : ℤ => (z : ZMod 4)) h
  simp only [Int.cast_add, Int.cast_pow, Int.cast_natCast] at h'
  rw [h', ← ZMod.natCast_mod, hp]
  rfl

/-- [proved-standard] **The hexagonal cell carries no prime `p ≡ 2 (mod 3)`.** -/
theorem hexagonal_cell_carries_no_inert_prime (p : ℕ) (hp : p % 3 = 2) (a b : ℤ) :
    a ^ 2 + a * b + b ^ 2 ≠ (p : ℤ) := by
  intro h
  have key : ∀ x y : ZMod 3, x ^ 2 + x * y + y ^ 2 ≠ 2 := by decide
  apply key (a : ZMod 3) (b : ZMod 3)
  have h' := congrArg (fun z : ℤ => (z : ZMod 3)) h
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at h'
  rw [h', ← ZMod.natCast_mod, hp]
  rfl

/-- The symmetric cell of discriminant `−23`. -/
def symmetricCell (x y : ℤ) : ℤ := x ^ 2 + x * y + 6 * y ^ 2

/-- The chiral cells of discriminant `−23`, of hand `s = ±1`. -/
def chiralCell (s x y : ℤ) : ℤ := 2 * x ^ 2 + s * x * y + 3 * y ^ 2

/-- [proved-standard] The three cells share the discriminant `−23`. -/
theorem cells_share_discriminant :
    (1 : ℤ) ^ 2 - 4 * 1 * 6 = -23 ∧ (1 : ℤ) ^ 2 - 4 * 2 * 3 = -23 ∧ (-1 : ℤ) ^ 2 - 4 * 2 * 3 = -23 := by
  norm_num

/-- [proved-standard] **The mirror swaps the hand:** `(x, y) ↦ (x, −y)` carries one chiral cell to the other. -/
theorem mirror_swaps_hand (x y : ℤ) : chiralCell 1 x (-y) = chiralCell (-1) x y := by
  unfold chiralCell; ring

/-- [proved-standard] The mirror reverses orientation: its determinant is `−1`. -/
theorem mirror_reverses_orientation : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
  simp [Matrix.det_fin_two]

/-- [proved-standard] **A chiral cell never carries one:** `2x² ± xy + 3y² ≠ 1`. -/
theorem chiral_cell_misses_one (s : ℤ) (hs : s = 1 ∨ s = -1) (x y : ℤ) : chiralCell s x y ≠ 1 := by
  unfold chiralCell
  intro h
  have h8 : (4 * x + s * y) ^ 2 + 23 * y ^ 2 = 8 := by
    rcases hs with rfl | rfl <;> nlinarith
  by_cases hy : y = 0
  · subst hy
    have : (2 : ℤ) ∣ 1 := ⟨x ^ 2, by linarith⟩
    norm_num at this
  · have hy2 : 0 < y ^ 2 := by positivity
    nlinarith [sq_nonneg (4 * x + s * y)]

/-- [proved-standard] **The symmetric cell and the chiral cells are different crystals:** the symmetric cell carries `1` at
`(1, 0)`; neither chiral cell carries it. -/
theorem symmetric_and_chiral_are_different_crystals :
    symmetricCell 1 0 = 1 ∧ ∀ s : ℤ, (s = 1 ∨ s = -1) → ∀ x y : ℤ, chiralCell s x y ≠ 1 :=
  ⟨by unfold symmetricCell; norm_num, fun s hs x y => chiral_cell_misses_one s hs x y⟩

/-! ## 7. The boost's time is the area under the hyperbola -/

/-- [proved-standard] **The area under the hyperbola is the logarithm:** `∫₁ˣ dt/t = log x`. -/
theorem area_under_the_hyperbola {x : ℝ} (hx : 0 < x) : ∫ t in (1 : ℝ)..x, t⁻¹ = Real.log x := by
  rw [integral_inv_of_pos one_pos hx, div_one]

/-- [proved-standard] **The boost slides the area:** `∫_{λa}^{λb} dt/t = ∫_a^b dt/t` for `λ, a, b > 0`. -/
theorem boost_slides_the_area {a b l : ℝ} (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) :
    ∫ t in (l * a)..(l * b), t⁻¹ = ∫ t in a..b, t⁻¹ := by
  rw [integral_inv_of_pos (mul_pos hl ha) (mul_pos hl hb), integral_inv_of_pos ha hb,
    mul_div_mul_left _ _ hl.ne']

/-- [proved-standard] The boost `(u, v) ↦ (λu, v/λ)` keeps area: its determinant is one. -/
theorem boost_keeps_area (l : ℝ) (hl : l ≠ 0) : (!![l, 0; 0, l⁻¹] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
  simp [Matrix.det_fin_two, hl]

/-- [proved-standard] **Pell's boost** `(x, y) ↦ (3x + 4y, 2x + 3y)` keeps `x² − 2y²`. -/
theorem pell_boost (x y : ℤ) : (3 * x + 4 * y) ^ 2 - 2 * (2 * x + 3 * y) ^ 2 = x ^ 2 - 2 * y ^ 2 := by
  ring

/-- [proved-standard] Pell's boost has determinant one and trace six: a boost, so it never returns. -/
theorem pell_boost_is_a_boost :
    (!![3, 4; 2, 3] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧ (!![3, 4; 2, 3] : Matrix (Fin 2) (Fin 2) ℤ).trace = 6 ∧
      ∀ n : ℕ, 0 < n → (!![3, 4; 2, 3] : Matrix (Fin 2) (Fin 2) ℤ) ^ n ≠ 1 := by
  have hd : (!![3, 4; 2, 3] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by simp [Matrix.det_fin_two]
  have ht : (!![3, 4; 2, 3] : Matrix (Fin 2) (Fin 2) ℤ).trace = 6 := by norm_num [Matrix.trace_fin_two]
  refine ⟨hd, ht, fun n hn h => ?_⟩
  have hle := Holonics.Geometry.Crystallographic.trace_sq_le _ hd hn h
  rw [ht] at hle
  norm_num at hle

end Holonics.Geometry.ConicsInLattices
