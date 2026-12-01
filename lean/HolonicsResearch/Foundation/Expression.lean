import Mathlib

/-!
# A part is expressed while its tension pays its price, two tubes share or one takes all by the sign of `μ − 1`, a loop through a facet and its adjoint never turns against itself, and a store's mixing is set by its keep alone

Source: the record
`2026-12-01_A_PART_IS_EXPRESSED_WHILE_ITS_TENSION_PAYS_ITS_UPKEEP_AT_ONE_PRICE_A_CENTER_IS_A_LIMB_WHOSE_PORTS_ARE_HER_OTHER_PARTS_AND_IT_JOINS_TWO_LIMBS_AT_THE_CLOCK_THEY_SHARE_THROUGH_A_STORE_THAT_COVERS_THEIR_LAG.md`
(atlas `holarchy.expression-pays-upkeep-at-one-price`, `fluid.two-tubes-share-or-one-takes-all`,
`receiver.facet-adjoint-loop`, `holarchy.center-store-covers-lag`). The growth of a contact by its flux
stands as `fluid.adaptive-conductance`; a face founded from a pool as `contact.pool-founding`; the
price of a cell as `code.capacity-price`.

What is proved.

1. **A part grows unit by unit while its marginal tension exceeds its price** (`units_while_pays`):
   where the units' marginal gains `a i` stand above the price `p` below `K` and at or under it from `K`
   on, no count of units nets more than `K`: `Σ_(i<k) (a i − p) ≤ Σ_(i<K) (a i − p)`. A part whose
   first unit does not pay (`K = 0`) is not expressed, and one whose marginal gains fall under the
   price is retired to the count where they last paid.
2. **A founding pays over its life** (`founding_threshold`): with a founding cost `F` and a life `τ > 0`,
   `(g − p) τ > F` iff `g > p + F/τ`. A founding pays its choice and its coordinates and a held part its
   coordinates alone, so founding stands above keeping: the band between them is the hysteresis that
   keeps a part from being founded and retired on each grip.
3. **Two tubes on one flux share it or one takes it** (`two_tube_rate`): under `dD/dt = q^μ − D` with
   `q` a tube's share of the flux `I`, at the even split `D = (I/2)^μ` the split's perturbation grows at
   `μ (I/2)^(μ − 1) (I/2)/D − 1 = μ − 1`: shared below one, neutral at one (a mechanism), taken by one
   tube above one.
4. **A loop through a facet and its adjoint never turns a reading against itself**
   (`adjoint_loop`, `adjoint_loop_nonneg`): `x ⬝ (Eᵀ (E x)) = ‖E x‖² ≥ 0`. A writing facet grown as
   the transpose of a reading facet closes a loop of nonnegative gain.
5. **A store's mixing is set by its keep alone** (`store_mixing`): a store of keep `a ≠ 0` holds a drive
   `ℓ + g` steps old at `a^g` of one `ℓ` steps old, whatever `ℓ`. A center whose keep reaches across a
   lag holds the utterance before at `a^g` of the present, `g` the steps between them.
-/

namespace Holonics.Expression

open Finset Matrix

theorem units_while_pays (a : ℕ → ℝ) (p : ℝ) (K : ℕ) (hlo : ∀ i < K, p < a i)
    (hhi : ∀ i, K ≤ i → a i ≤ p) (k : ℕ) :
    ∑ i ∈ range k, (a i - p) ≤ ∑ i ∈ range K, (a i - p) := by
  rcases le_total k K with h | h
  · rw [← Finset.sum_range_add_sum_Ico _ h]
    have : 0 ≤ ∑ i ∈ Ico k K, (a i - p) :=
      Finset.sum_nonneg fun i hi => by
        have := hlo i (Finset.mem_Ico.mp hi).2; linarith
    linarith
  · rw [← Finset.sum_range_add_sum_Ico _ h]
    have : ∑ i ∈ Ico K k, (a i - p) ≤ 0 :=
      Finset.sum_nonpos fun i hi => by
        have := hhi i (Finset.mem_Ico.mp hi).1; linarith
    linarith

theorem founding_threshold (g p F τ : ℝ) (hτ : 0 < τ) :
    F < (g - p) * τ ↔ p + F / τ < g := by
  rw [← div_lt_iff₀ hτ]
  constructor <;> intro h <;> linarith

theorem two_tube_rate (I μ D : ℝ) (hI : 0 < I) (hD : D = (I / 2) ^ μ) :
    μ * (I / 2) ^ (μ - 1) * ((I / 2) / D) - 1 = μ - 1 := by
  have hx : 0 < I / 2 := by positivity
  have hDpos : 0 < D := by rw [hD]; exact Real.rpow_pos_of_pos hx μ
  rw [Real.rpow_sub_one hx.ne', hD]
  have : 0 < (I / 2) ^ μ := Real.rpow_pos_of_pos hx μ
  field_simp

theorem adjoint_loop {m n : Type*} [Fintype m] [Fintype n] (E : Matrix m n ℝ) (x : n → ℝ) :
    x ⬝ᵥ (E.transpose *ᵥ (E *ᵥ x)) = (E *ᵥ x) ⬝ᵥ (E *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem adjoint_loop_nonneg {m n : Type*} [Fintype m] [Fintype n] (E : Matrix m n ℝ) (x : n → ℝ) :
    0 ≤ x ⬝ᵥ (E.transpose *ᵥ (E *ᵥ x)) := by
  rw [adjoint_loop]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem store_mixing (a : ℝ) (ha : a ≠ 0) (ℓ g : ℕ) : a ^ (ℓ + g) / a ^ ℓ = a ^ g := by
  rw [pow_add, mul_div_cancel_left₀ _ (pow_ne_zero ℓ ha)]

end Holonics.Expression
