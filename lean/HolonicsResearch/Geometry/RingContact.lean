import HolonicsResearch.Geometry.RingGroup
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic

/-!
# A ring's medium, read locally: a receiver reads whole modes or none, a contact adds the pair and leaves an area, a ring answers a
drive by its own gain and turn, and a switch opens where two clocks coincide

[proved-standard] Source: the record of December 5 on a ring's medium read locally
(`research/records/2026-12-05_A_RINGS_MEDIUM_READ_LOCALLY_A_RECEIVER_READS_WHOLE_MODES_OR_NONE_A_CONTACT_ADDS_THE_PAIR_AND_LEAVES_AN_AREA_A_RING_ANSWERS_BY_ITS_IMPEDANCE_AND_A_SWITCH_OPENS_WHERE_TWO_CLOCKS_COINCIDE.md`),
the five asks of the level-0 lead, built on
`Geometry/ShiftClock`, `RingMoves`, `RingGroup` and `RingFold`. A ring's state is a function on its sites; every move acts about
the state's own origin (a word `W(s, c)`, a dilation, the turn), and nothing is looked up by position.

What is proved.

1. **A receiver reads whole modes or none** (`fold_mode`). A receiver that cannot tell the points of a subgroup `K` apart reads
   a state by its fold, the sum over `K` around each point. A mode `ψ` folds to `|K|·ψ` when `ψ` is constant on `K` and to `0`
   otherwise: the cut at the receiver's resolution is a subgroup, and a mode below it cancels around its fibre, it is not
   approximated. The fold follows every shift (`fold_shift`) and every clock whose character is constant on `K`
   (`fold_clock`). On a ring of `n = m·d` sites read at `m`, `K` is the multiples of `m`, and the modes constant on it are the
   multiples of `d` (read from the definition, not stated as a theorem here).
2. **A contact adds the pair and leaves an area** (`weyl_comp`, `weyl_cancel`): `W(s, c)·W(s′, c′) = ψ(h(c s′ − c′ s))·W(s + s′,
   c + c′)`. What crosses a contact is the pair; the shift and the clock add, and the phase left at the joint is half the
   area `c s′ − c′ s`. A word meets its opposite and nothing is left. **Fusion adds momenta** (`modes_fuse`): two modes
   multiplied at a site are the mode of the sum. **Opposite phases cancel over a cycle** (`cycle_cancels`): for a primitive
   character, a mode that is not constant sums to zero over the ring. Fission is Fourier's splitting into modes
   (`ShiftClock.fourierBar_fourier`).
3. **A ring answers a drive by its own impedance** (`response_balance`, `response_gain_le`, `response_polarity`,
   `response_absorbs`). A mode that carries itself by `μ` a tick (its turn times its leak), driven at one unit a tick in the
   drive's frame, settles at `A = 1/(1 − μ)`: `A = μ A + 1`. For `‖μ‖ = ρ < 1`, `‖A‖ ≤ 1/(1 − ρ)`, reached at zero detuning (the
   ring answers most where its mode turns with the drive); `Im A = Im μ/|1 − μ|²`, so the response leads or lags by the sign of
   the detuning, a turn one way or the other set by the ring; and `Re A > 0`: the ring absorbs. A delay is the special case of
   a response of gain one and no absorption; it is not a primitive.
4. **A switch opens where two clocks coincide** (`switch_opens_once`, `switch_never_across_a_common_factor`). Two worldlines
   stepping one site a tick on rings of `a` and `b` sites meet at the pair of sites `(x, y)` at exactly one tick of `a·b` when
   `a` and `b` are coprime, and never when `x` and `y` differ modulo a common factor `g`: a common factor splits the switches
   into `g` classes that never exchange.

Sources, `from training`: Fourier analysis on finite abelian groups; the Weyl–Heisenberg composition law; the driven damped
oscillator's response; the Chinese remainder theorem. Every statement is written from the definitions here.

Computational object: the helical pair interaction on a ring (the pair `(s, c)` and its moves), its receiver (the fold), and the
pair contact between two rings (the coincidence of their clocks).

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Geometry.RingContact

open Finset

/-! ## 1. A receiver reads whole modes or none -/

section Receiver

variable {G R : Type*} [AddCommGroup G] [CommRing R]

/-- [definition] The receiver's fold: what it reads at `x` is the sum over the points of `K` it cannot tell from `x`. -/
def fold (K : AddSubgroup G) [Fintype K] (f : G → R) (x : G) : R := ∑ t : K, f (x + t)

open Classical in
/-- [proved-standard] **A receiver reads whole modes or none:** a mode folds to `|K|·ψ` when it is constant on `K` and to zero
otherwise. -/
theorem fold_mode [IsDomain R] (K : AddSubgroup G) [Fintype K] (ψ : AddChar G R) (x : G) :
    fold K ψ x = if (∀ t : K, ψ t = 1) then (Fintype.card K : R) * ψ x else 0 := by
  unfold fold
  simp_rw [AddChar.map_add_eq_mul, ← Finset.mul_sum]
  split_ifs with h
  · simp [h, mul_comm]
  · have hne : ψ.compAddMonoidHom K.subtype ≠ 1 := by
      intro h1
      apply h
      intro t
      have := congrArg (fun χ : AddChar K R => χ t) h1
      simpa using this
    have hs := AddChar.sum_eq_zero_of_ne_one hne
    simp only [AddChar.compAddMonoidHom_apply, AddSubgroup.coe_subtype] at hs
    rw [hs, mul_zero]

/-- [proved-standard] **The fold follows every shift.** -/
theorem fold_shift (K : AddSubgroup G) [Fintype K] (f : G → R) (s x : G) :
    fold K (fun y => f (y - s)) x = fold K f (x - s) := by
  unfold fold
  apply sum_congr rfl
  intro t _
  rw [sub_add_eq_add_sub]

/-- [proved-standard] **The fold follows a clock whose character is constant on `K`.** -/
theorem fold_clock (K : AddSubgroup G) [Fintype K] (χ : AddChar G R) (hχ : ∀ t : K, χ t = 1) (f : G → R) (x : G) :
    fold K (fun y => χ y * f y) x = χ x * fold K f x := by
  unfold fold
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro t _
  show χ (x + t) * f (x + t) = χ x * f (x + t)
  rw [AddChar.map_add_eq_mul, hχ t, mul_one]

end Receiver

/-! ## 2. A contact adds the pair and leaves an area -/

section Contact

open Holonics.Geometry.RingGroup (weyl)

variable {n : ℕ} {R : Type*} [CommRing R]

/-- [proved-standard] **A contact adds the pair and leaves half the area:**
`W(s, c)·W(s′, c′) = ψ(h(c s′ − c′ s))·W(s + s′, c + c′)`. -/
theorem weyl_comp (ψ : AddChar (ZMod n) R) {h : ZMod n} (hh : 2 * h = 1) (s c s' c' : ZMod n) (f : ZMod n → R) (a : ZMod n) :
    weyl ψ h s c (weyl ψ h s' c' f) a = ψ (h * (c * s' - c' * s)) * weyl ψ h (s + s') (c + c') f a := by
  simp only [weyl]
  rw [← mul_assoc, ← AddChar.map_add_eq_mul, ← mul_assoc, ← AddChar.map_add_eq_mul]
  have harg : c * (a - h * s) + c' * (a - s - h * s') = h * (c * s' - c' * s) + (c + c') * (a - h * (s + s')) := by
    linear_combination (c' * s) * hh
  rw [harg, show a - s - s' = a - (s + s') by ring]

/-- [proved-standard] **A word meets its opposite and nothing is left.** -/
theorem weyl_cancel (ψ : AddChar (ZMod n) R) {h : ZMod n} (hh : 2 * h = 1) (s c : ZMod n) (f : ZMod n → R) (a : ZMod n) :
    weyl ψ h s c (weyl ψ h (-s) (-c) f) a = f a := by
  rw [weyl_comp ψ hh]
  simp only [weyl]
  rw [show c * -s - -c * s = 0 by ring, show c + -c = 0 by ring, show s + -s = 0 by ring]
  simp

/-- [proved-standard] **Fusion adds momenta:** two modes multiplied at a site are the mode of the sum. -/
theorem modes_fuse (ψ : AddChar (ZMod n) R) (j k a : ZMod n) : ψ (j * a) * ψ (k * a) = ψ ((j + k) * a) := by
  rw [← AddChar.map_add_eq_mul, add_mul]

/-- [proved-standard] **Opposite phases cancel over a cycle:** for a primitive character, a mode that is not constant sums to
zero around the ring. -/
theorem cycle_cancels [NeZero n] [IsDomain R] {ψ : AddChar (ZMod n) R} (hψ : ψ.IsPrimitive) {k : ZMod n} (hk : k ≠ 0) :
    ∑ a : ZMod n, ψ (k * a) = 0 := by
  have hne : ψ.mulShift k ≠ 1 := hψ hk
  have := AddChar.sum_eq_zero_of_ne_one hne
  simpa [AddChar.mulShift_apply] using this

end Contact

/-! ## 3. A ring answers a drive by its own impedance -/

section Impedance

/-- [proved-standard] **The balance:** the response `A = 1/(1 − μ)` of a mode that carries itself by `μ` a tick, driven by one
unit a tick, satisfies `A = μ A + 1`. -/
theorem response_balance (μ : ℂ) (hμ : μ ≠ 1) : (1 - μ)⁻¹ = μ * (1 - μ)⁻¹ + 1 := by
  have h : (1 - μ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ)
  field_simp
  ring

/-- [proved-standard] **The gain is largest at zero detuning:** for `‖μ‖ = ρ < 1`, `‖1/(1 − μ)‖ ≤ 1/(1 − ρ)`, with equality at
`μ = ρ`. -/
theorem response_gain_le (μ : ℂ) (hμ : ‖μ‖ < 1) : ‖(1 - μ)⁻¹‖ ≤ (1 - ‖μ‖)⁻¹ := by
  have h1 : 0 < 1 - ‖μ‖ := by linarith
  have h2 : 1 - ‖μ‖ ≤ ‖1 - μ‖ := by
    have := norm_sub_norm_le (1 : ℂ) μ
    simpa using this
  rw [norm_inv]
  exact inv_anti₀ h1 h2

theorem response_gain_at_resonance (ρ : ℝ) (hρ : ρ < 1) : ‖(1 - (ρ : ℂ))⁻¹‖ = (1 - ρ)⁻¹ := by
  rw [norm_inv, show (1 : ℂ) - (ρ : ℂ) = ((1 - ρ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]

/-- [proved-standard] **The polarity is the detuning's:** `Im(1/(1 − μ)) = Im μ/|1 − μ|²`. -/
theorem response_polarity (μ : ℂ) : ((1 - μ)⁻¹).im = μ.im / Complex.normSq (1 - μ) := by
  rw [Complex.inv_im]
  simp

/-- [proved-standard] **The ring absorbs:** for `‖μ‖ < 1`, `Re(1/(1 − μ)) > 0`. -/
theorem response_absorbs (μ : ℂ) (hμ : ‖μ‖ < 1) : 0 < ((1 - μ)⁻¹).re := by
  rw [Complex.inv_re]
  have hre : μ.re < 1 := by
    have := Complex.re_le_norm μ
    linarith
  have hne : (1 - μ) ≠ 0 := by
    intro h
    have : μ = 1 := by linear_combination -h
    rw [this, norm_one] at hμ
    exact lt_irrefl _ hμ
  apply div_pos
  · simp only [Complex.sub_re, Complex.one_re]
    linarith
  · exact Complex.normSq_pos.mpr hne

end Impedance

/-! ## 4. A switch opens where two clocks coincide -/

section Switch

/-- [proved-standard] **A switch opens once a product period:** on coprime rings of `a` and `b` sites, exactly one tick of
`a·b` puts the first worldline at `x` and the second at `y`. -/
theorem switch_opens_once {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (x y : ℕ) :
    ((range (a * b)).filter (fun t => t % a = x % a ∧ t % b = y % b)).card = 1 := by
  rw [card_eq_one]
  obtain ⟨k, hka, hkb⟩ := Nat.chineseRemainder hab x y
  have hab0 : 0 < a * b := Nat.mul_pos ha hb
  refine ⟨k % (a * b), ?_⟩
  ext t
  simp only [mem_filter, mem_range, mem_singleton]
  constructor
  · rintro ⟨ht, hta, htb⟩
    have h1 : t ≡ k [MOD a] := hta.trans hka.symm
    have h2 : t ≡ k [MOD b] := htb.trans hkb.symm
    have h3 : t ≡ k [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨h1, h2⟩
    have : t % (a * b) = k % (a * b) := h3
    rwa [Nat.mod_eq_of_lt ht] at this
  · rintro rfl
    refine ⟨Nat.mod_lt _ hab0, ?_, ?_⟩
    · rw [Nat.mod_mod_of_dvd _ (dvd_mul_right a b)]
      exact hka
    · rw [Nat.mod_mod_of_dvd _ (dvd_mul_left b a)]
      exact hkb

/-- [proved-standard] **A common factor splits the switches:** if a tick puts the worldlines at `x` and `y` and `g` divides
both lengths, then `x ≡ y` modulo `g`. -/
theorem switch_never_across_a_common_factor {a b g t x y : ℕ} (hga : g ∣ a) (hgb : g ∣ b) (hx : t ≡ x [MOD a])
    (hy : t ≡ y [MOD b]) : x ≡ y [MOD g] :=
  ((Nat.ModEq.of_dvd hga hx).symm).trans (Nat.ModEq.of_dvd hgb hy)

/-- [proved-standard] **Rings of five, seven and nine sites:** every pair of sites of two of them opens once a product
period. -/
theorem five_seven_nine_switch_once (x y : ℕ) :
    ((range (5 * 7)).filter (fun t => t % 5 = x % 5 ∧ t % 7 = y % 7)).card = 1 ∧
      ((range (5 * 9)).filter (fun t => t % 5 = x % 5 ∧ t % 9 = y % 9)).card = 1 ∧
      ((range (7 * 9)).filter (fun t => t % 7 = x % 7 ∧ t % 9 = y % 9)).card = 1 :=
  ⟨switch_opens_once (by norm_num) (by norm_num) (by norm_num) x y,
    switch_opens_once (by norm_num) (by norm_num) (by norm_num) x y,
    switch_opens_once (by norm_num) (by norm_num) (by norm_num) x y⟩

end Switch

end Holonics.Geometry.RingContact
