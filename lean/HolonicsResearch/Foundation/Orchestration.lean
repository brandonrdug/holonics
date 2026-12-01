import Mathlib

/-!
# Orchestration: a body splits a craft across its parts or across time, a pin is a cycle that carries a stress, and a conductor buys the coherent factor

Source: the record
`2026-11-30_A_CRAFT_IS_SPLIT_ACROSS_PARTS_OR_ACROSS_TIME_THROUGH_A_STORE_OF_PARTIALS_A_CONDUCTOR_IS_A_FASTER_CHANNEL_THAT_BUYS_THE_COHERENT_FACTOR_A_PIN_IS_A_CYCLE_THAT_CARRIES_A_STRESS_AND_A_MASS_IS_THE_HELD_PART_OF_A_CURRENT.md`
(atlas `holarchy.stresses-minus-mechanisms`, `holarchy.conductor-coherent-factor`,
`radix.de-bruijn-one-walk`, `radix.driven-remainder-digit`, `floor.lloyd-ops-per-bit-per-crossing`,
`em.held-store-sets-the-speed`, `contact.capstan-hold-multiplies`). The work-depth bound that
splits a craft across parts or across time stands as `holarchy.work-depth-bound`.

What is proved.

1. **Stresses minus mechanisms** (`stresses_sub_motions`, `maxwell_calladine`): for any matrix
   `R` over a field, the dimension of `ker Rᵀ` (the loads the bars carry with no load outside:
   self-stresses) less the dimension of `ker R` (the motions that stretch no bar) is rows less
   columns. For a framework of `b` bars on `j` joints in `d` dimensions, with `t` trivial motions,
   `s − m = b − d j + t` (Maxwell 1864, Calladine 1978).
2. **The conductor's factor** (`signPower`, `signPower_eq`, `coherent_power`): over every pattern
   of signs, the powers of a sum of amplitudes add up to `2ⁿ` times the sum of their powers (an
   ensemble with no shared phase delivers `N` times one part's power), while `N` equal parts in
   phase deliver `N²` times it.
3. **One walk between any two words** (`deBruijn_one_walk`): in the shift register of length
   `n`, appending `n` letters to any state ends at those letters, so exactly one walk of `n`
   steps joins any two states: the de Bruijn graph's `Aⁿ` is the all-ones matrix.
4. **A driven remainder emits a digit with at most one carry** (`driven_digit_bounds`): a
   remainder `x ∈ [0, 1)` multiplied by the radix `b` and driven by a partial `r ∈ [0, 1)` has
   integer part in `[0, b]`; it reaches `b` only when the partial carries.
5. **Lloyd's ratio** (`lloyd_ratio`): at both the Margolus–Levitin and the Bekenstein floor, the
   operations a body makes in one crossing of light, per bit it holds, are `2 ln 2 / π²`, for
   every energy and radius.
6. **A held store sets the speed** (`held_store_speed`, `phase_times_group`): for
   `ω(k) = √(a + c² k²)` with `a > 0` (a plasma's `ω_p²`, or `m² c⁴` for a mass), the speed of the
   current is `c² k / ω` and the phase speed times it is `c²`.
7. **Holds multiply across crossings** (`capstan_compose`, `capstan_hasDerivAt`): `T₀ e^(μθ)`
   solves `dT/dθ = μ T`, and wraps compose by multiplying their holds.
-/

namespace Holonics.Orchestration

open Matrix

/-! ## 1. Stresses minus mechanisms -/

/-- For any matrix over a field, self-stresses (`ker Rᵀ`) less motions (`ker R`) is rows less
columns: rank–nullity on both sides with the rank of the transpose. -/
theorem stresses_sub_motions {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    (R : Matrix m n K) :
    (Module.finrank K (LinearMap.ker Rᵀ.mulVecLin) : ℤ)
        - Module.finrank K (LinearMap.ker R.mulVecLin)
      = Fintype.card m - Fintype.card n := by
  have h1 := LinearMap.finrank_range_add_finrank_ker R.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker Rᵀ.mulVecLin
  have hr : Rᵀ.rank = R.rank := rank_transpose R
  unfold Matrix.rank at hr
  rw [Module.finrank_fintype_fun_eq_card] at h1 h2
  omega

/-- Maxwell–Calladine: a framework of `bars` on `joints × Fin d` coordinates whose motions are
`m` mechanisms beside `t` trivial motions carries `s − m = b − d j + t` self-stresses. -/
theorem maxwell_calladine {K bars joints : Type*} [Field K] [Fintype bars] [Fintype joints]
    (d : ℕ) (R : Matrix bars (joints × Fin d) K) (mech t : ℕ)
    (hm : Module.finrank K (LinearMap.ker R.mulVecLin) = mech + t) :
    (Module.finrank K (LinearMap.ker Rᵀ.mulVecLin) : ℤ) - mech
      = Fintype.card bars - d * Fintype.card joints + t := by
  have h := stresses_sub_motions R
  rw [hm, Fintype.card_prod, Fintype.card_fin] at h
  push_cast at h
  linarith

/-! ## 2. The conductor's factor -/

/-- The power of `S + Σ ±aₖ` summed over every pattern of signs. -/
noncomputable def signPower : List ℂ → ℂ → ℝ
  | [], S => Complex.normSq S
  | a :: l, S => signPower l (S + a) + signPower l (S - a)

/-- Over every pattern of signs the cross terms cancel: the summed power is `2ⁿ` times the
power of the offset plus the parts' powers. -/
theorem signPower_eq (l : List ℂ) (S : ℂ) :
    signPower l S = 2 ^ l.length * (Complex.normSq S + (l.map Complex.normSq).sum) := by
  induction l generalizing S with
  | nil => simp [signPower]
  | cons a l ih =>
    simp only [signPower, ih, List.length_cons, List.map_cons, List.sum_cons, pow_succ,
      Complex.normSq_add, Complex.normSq_sub]
    ring

/-- With no shared phase, `n` parts of one amplitude deliver `n` times its power on average over
the signs; in phase they deliver `n²` times it. -/
theorem coherent_power (a : ℂ) (n : ℕ) :
    signPower (List.replicate n a) 0 / 2 ^ n = n * Complex.normSq a ∧
      Complex.normSq ((n : ℂ) * a) = (n : ℝ) ^ 2 * Complex.normSq a := by
  refine ⟨?_, ?_⟩
  · rw [signPower_eq, List.length_replicate, List.map_replicate, List.sum_replicate]
    simp
  · rw [Complex.normSq_mul, Complex.normSq_natCast]
    ring

/-! ## 3. One walk between any two words -/

/-- In the shift register of length `n` (a state is the last `n` letters), appending `w` with
`|w| = n` to the state `u` ends at `v` exactly when `w = v`: one walk of `n` steps joins any two
states, so `Aⁿ` is all ones and a walk is uniform after `n` steps. -/
theorem deBruijn_one_walk {α : Type*} (u v w : List α) (hu : u.length = w.length) :
    (u ++ w).drop w.length = v ↔ w = v := by
  rw [← hu, List.drop_left]

/-! ## 4. A driven remainder emits a digit with at most one carry -/

/-- `b x + r` with `x, r ∈ [0, 1)` has integer part in `[0, b]`. -/
theorem driven_digit_bounds (b : ℕ) (x r : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (hr0 : 0 ≤ r)
    (hr1 : r < 1) : 0 ≤ ⌊(b : ℝ) * x + r⌋ ∧ ⌊(b : ℝ) * x + r⌋ ≤ b := by
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  refine ⟨Int.floor_nonneg.mpr (by positivity), ?_⟩
  have hlt : (b : ℝ) * x + r < ((b : ℤ) + 1 : ℤ) := by
    push_cast
    nlinarith
  have := Int.floor_lt.mpr hlt
  omega

/-! ## 5. Lloyd's ratio -/

/-- Operations in one crossing `2R/c` at the Margolus–Levitin rate `2E/(πħ)`, per bit at the
Bekenstein bound `2πER/(ħ c ln 2)`, is `2 ln 2 / π²` whatever the energy and the radius. -/
theorem lloyd_ratio (E R ħ c : ℝ) (hE : E ≠ 0) (hR : R ≠ 0) (hħ : ħ ≠ 0) (hc : c ≠ 0) :
    (2 * E / (Real.pi * ħ)) * (2 * R / c) / (2 * Real.pi * E * R / (ħ * c * Real.log 2))
      = 2 * Real.log 2 / Real.pi ^ 2 := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp

/-! ## 6. A held store sets the speed -/

/-- For `ω(k) = √(a + c² k²)`, `a > 0`, the current's speed is `c² k / ω(k)`. -/
theorem held_store_speed (a c k : ℝ) (ha : 0 < a) :
    HasDerivAt (fun k => Real.sqrt (a + c ^ 2 * k ^ 2))
      (c ^ 2 * k / Real.sqrt (a + c ^ 2 * k ^ 2)) k := by
  have hpos : 0 < a + c ^ 2 * k ^ 2 := by positivity
  have hin : HasDerivAt (fun k => a + c ^ 2 * k ^ 2) (c ^ 2 * (2 * k)) k := by
    have := ((hasDerivAt_id k).pow 2).const_mul (c ^ 2) |>.const_add a
    simpa using this
  have := hin.sqrt hpos.ne'
  convert this using 1
  field_simp

/-- The phase speed `ω/k` times the current's speed `c² k/ω` is `c²`. -/
theorem phase_times_group (a c k : ℝ) (ha : 0 < a) (hk : k ≠ 0) :
    (Real.sqrt (a + c ^ 2 * k ^ 2) / k) * (c ^ 2 * k / Real.sqrt (a + c ^ 2 * k ^ 2)) = c ^ 2 := by
  have hs : Real.sqrt (a + c ^ 2 * k ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

/-! ## 7. Holds multiply across crossings -/

/-- The capstan: wraps of angles `θ₁` and `θ₂` hold `e^(μθ₁)` and `e^(μθ₂)`, and together the
product. -/
theorem capstan_compose (T₀ μ θ₁ θ₂ : ℝ) :
    T₀ * Real.exp (μ * (θ₁ + θ₂)) = (T₀ * Real.exp (μ * θ₁)) * Real.exp (μ * θ₂) := by
  rw [mul_add, Real.exp_add]
  ring

/-- `T₀ e^(μθ)` solves the capstan's balance `dT/dθ = μ T`. -/
theorem capstan_hasDerivAt (T₀ μ θ : ℝ) :
    HasDerivAt (fun θ => T₀ * Real.exp (μ * θ)) (μ * (T₀ * Real.exp (μ * θ))) θ := by
  have := (((hasDerivAt_id θ).const_mul μ).exp).const_mul T₀
  simp only [id, mul_one] at this
  exact this.congr_deriv (by ring)

end Holonics.Orchestration
