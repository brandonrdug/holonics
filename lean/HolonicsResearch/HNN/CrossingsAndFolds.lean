import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Nothing leaks to nothing, a coupling runs between levels as a swing, and two receivers hold the lcm and share the gcd

[proved-standard] Source: the record of December 5 on crossings and folds
(`research/records/2026-12-05_NOTHING_LEAKS_TO_NOTHING_A_COUPLING_RUNS_BETWEEN_LEVELS_AS_A_SWING_AND_TWO_RECEIVERS_HOLD_THE_LCM_AND_SHARE_THE_GCD.md`),
the answer to three asks of the recomposition lead, beside `Geometry/RingContact` (a fold reads a mode whole or not at
all), `Foundation/Standing` (a rotation never makes a difference extinct) and `HNN/LeakingStore`.

What is proved.

1. **A leak passed to a parent keeps the total** (`leak_to_parent_keeps_the_total`, `halving_passes_half_up`): sites
   with a parent map hold charges; each releases what it leaks to its parent; the total over all sites is unchanged.
   Halving with the rest passed up is one case: `⌊c/2⌋ + (c − ⌊c/2⌋) = c`.
2. **What one mode absorbs drives another** (`skew_does_no_work`, `absorbed_power_drives_the_receiver`): a skew coupling
   does no work, `Σᵢⱼ xᵢ Kᵢⱼ xⱼ = 0`; with damping `dᵢ` on each mode and the absorbed power `2 Σ dᵢ xᵢ²` routed into a
   receiving store, the rate of `Σ xᵢ² + e` is zero.
3. **A coupling runs between levels as one of the three swings** (`marginal_step_is_a_shear`,
   `marginal_runs_by_the_log_of_scale`, `relevant_runs_as_a_power`): a marginal coupling's step `g ↦ g/(1 − βg)` is the
   action of the shear `[[1, 0], [−β, 1]]` and moves `1/g` by `−β` a level, so after `k` levels of ratio `b` the inverse
   coupling has moved by `β log(bᵏ)/log b`: logarithmic running is a shear counted in levels. A relevant or irrelevant
   coupling `g ↦ bʸ g` is a boost: after `k` levels it is `(bᵏ)ʸ g`, a power of the scale.
4. **Two receivers hold the lcm and share the gcd** (`joint_reading_is_lcm`, `shared_reading_is_gcd`,
   `joint_states_number_lcm`, `holdings_add_like_quotients`): readings mod `a` and mod `b` together determine the state
   mod `lcm(a, b)`; each determines it mod `gcd(a, b)`; the pairs realized number `lcm(a, b)`; and
   `log a + log b = log lcm(a, b) + log gcd(a, b)`, so on a uniform state the two receivers share `log gcd(a, b)` nats,
   none when the rings are coprime.

Sources, `from training`: the Möbius action of a coupling's step; the trichotomy relevant / marginal / irrelevant. The
rest is written here.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.HNN.CrossingsAndFolds

open Finset

/-! ## 1–2. Nothing leaks to nothing -/

/-- [proved-standard] **A leak passed to a parent keeps the total:** each site keeps `c s − l s` and its parent receives
`l s`; the total charge is unchanged. -/
theorem leak_to_parent_keeps_the_total {S : Type*} [Fintype S] [DecidableEq S] (par : S → S) (c l : S → ℕ)
    (hl : ∀ s, l s ≤ c s) :
    ∑ t, ((c t - l t) + ∑ s ∈ univ.filter (fun s => par s = t), l s) = ∑ t, c t := by
  rw [sum_add_distrib, Finset.sum_fiberwise univ par l, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  exact Nat.sub_add_cancel (hl t)

/-- [proved-standard] **Halving passes the rest up:** a site that keeps `⌊c/2⌋` and passes `c − ⌊c/2⌋` loses nothing. -/
theorem halving_passes_half_up {S : Type*} [Fintype S] [DecidableEq S] (par : S → S) (c : S → ℕ) :
    ∑ t, (c t / 2 + ∑ s ∈ univ.filter (fun s => par s = t), (c s - c s / 2)) = ∑ t, c t := by
  have h := leak_to_parent_keeps_the_total par c (fun s => c s - c s / 2) (fun s => Nat.sub_le _ _)
  rw [← h]
  apply sum_congr rfl
  intro t _
  congr 1
  omega

/-- [proved-standard] **A skew coupling does no work:** `Σᵢ Σⱼ xᵢ Kᵢⱼ xⱼ = 0` when `Kⱼᵢ = −Kᵢⱼ`. -/
theorem skew_does_no_work {n : ℕ} (K : Fin n → Fin n → ℝ) (hK : ∀ i j, K j i = -K i j) (x : Fin n → ℝ) :
    ∑ i, ∑ j, x i * K i j * x j = 0 := by
  have h : ∑ i, ∑ j, x i * K i j * x j = -∑ i, ∑ j, x i * K i j * x j := by
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rw [hK j i]
    ring
  linarith

/-- [proved-standard] **What one mode absorbs drives another:** with `ẋᵢ = Σⱼ Kᵢⱼ xⱼ − dᵢ xᵢ` (skew `K`) and the absorbed
power routed into a receiving store, `ė = 2 Σ dᵢ xᵢ²`, the total `Σ xᵢ² + e` has rate zero. -/
theorem absorbed_power_drives_the_receiver {n : ℕ} (K : Fin n → Fin n → ℝ) (hK : ∀ i j, K j i = -K i j)
    (d x xdot : Fin n → ℝ) (hx : ∀ i, xdot i = ∑ j, K i j * x j - d i * x i) (edot : ℝ)
    (he : edot = 2 * ∑ i, d i * x i ^ 2) :
    2 * ∑ i, x i * xdot i + edot = 0 := by
  have h1 : ∑ i, x i * xdot i = ∑ i, ∑ j, x i * K i j * x j - ∑ i, d i * x i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [hx i, mul_sub, Finset.mul_sum]
    have : ∑ j, x i * (K i j * x j) = ∑ j, x i * K i j * x j := sum_congr rfl (fun j _ => by ring)
    rw [this]
    ring
  rw [h1, he, skew_does_no_work K hK x]
  ring

/-! ## 3. A coupling runs between levels as a swing -/

/-- The action of `[[a, b], [c, d]]` on a coupling `g`. -/
noncomputable def act (a b c d g : ℝ) : ℝ := (a * g + b) / (c * g + d)

/-- [proved-standard] **A marginal coupling runs by a shear:** the step `g ↦ g/(1 − βg)` is the action of
`[[1, 0], [−β, 1]]` (trace two, determinant one), and it moves the inverse coupling by `−β`. -/
theorem marginal_step_is_a_shear (β g : ℝ) (hg : g ≠ 0) :
    act 1 0 (-β) 1 g = g / (1 - β * g) ∧ 1 / (g / (1 - β * g)) = 1 / g - β := by
  refine ⟨?_, ?_⟩
  · unfold act
    congr 1 <;> ring
  · field_simp

/-- [proved-standard] **Marginal running is a shear counted in levels:** after `k` levels of ratio `b > 1` the inverse
coupling has moved by `k β = β log(bᵏ)/log b`. -/
theorem marginal_runs_by_the_log_of_scale (β u₀ b : ℝ) (hb : 1 < b) (k : ℕ) :
    u₀ - k * β = u₀ - β * (Real.log (b ^ k) / Real.log b) := by
  have hlog : Real.log b ≠ 0 := (Real.log_pos hb).ne'
  rw [Real.log_pow]
  field_simp

/-- [proved-standard] **A relevant or irrelevant coupling runs as a power:** `k` steps of `g ↦ bʸ g` give `(bᵏ)ʸ g`. -/
theorem relevant_runs_as_a_power (b y g : ℝ) (hb : 0 ≤ b) (k : ℕ) :
    (b ^ y) ^ k * g = (b ^ k) ^ y * g := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb, ← Real.rpow_natCast b k, ← Real.rpow_mul hb, mul_comm y]

/-! ## 4. Two receivers hold the lcm and share the gcd -/

/-- [proved-standard] **The joint reading is the lcm quotient:** two states agree mod `a` and mod `b` exactly when they
agree mod `lcm(a, b)`. -/
theorem joint_reading_is_lcm (a b x y : ℕ) :
    (x ≡ y [MOD a] ∧ x ≡ y [MOD b]) ↔ x ≡ y [MOD Nat.lcm a b] := by
  have hl : Int.lcm (a : ℤ) (b : ℤ) = Nat.lcm a b := by simp [Int.lcm]
  rw [← Int.natCast_modEq_iff, ← Int.natCast_modEq_iff, ← Int.natCast_modEq_iff,
    Int.modEq_and_modEq_iff_modEq_lcm, hl]

/-- [proved-standard] **The shared reading is the gcd quotient:** a reading mod `a` determines the reading mod
`gcd(a, b)`, and so does a reading mod `b`. -/
theorem shared_reading_is_gcd (a b x y : ℕ) :
    (x ≡ y [MOD a] → x ≡ y [MOD Nat.gcd a b]) ∧ (x ≡ y [MOD b] → x ≡ y [MOD Nat.gcd a b]) :=
  ⟨Nat.ModEq.of_dvd (Nat.gcd_dvd_left a b), Nat.ModEq.of_dvd (Nat.gcd_dvd_right a b)⟩

/-- [proved-standard] **The joint states number `lcm(a, b)`:** the pairs `(x mod a, x mod b)` over `x < lcm(a, b)` are
distinct. -/
theorem joint_states_number_lcm (a b : ℕ) :
    ((range (Nat.lcm a b)).image (fun x => (x % a, x % b))).card = Nat.lcm a b := by
  rw [card_image_of_injOn, card_range]
  intro x hx y hy hxy
  simp only [coe_range, Set.mem_Iio] at hx hy
  simp only [Prod.mk.injEq] at hxy
  have h := (joint_reading_is_lcm a b x y).1 ⟨hxy.1, hxy.2⟩
  unfold Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

/-- [proved-standard] **Holdings add like quotients:** `log a + log b = log lcm(a, b) + log gcd(a, b)`. On a uniform state
the two receivers hold `log a` and `log b`, together `log lcm(a, b)`, and share `log gcd(a, b)`. -/
theorem holdings_add_like_quotients (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Real.log a + Real.log b = Real.log (Nat.lcm a b) + Real.log (Nat.gcd a b) := by
  have hg : (0 : ℝ) < Nat.gcd a b := by exact_mod_cast Nat.gcd_pos_of_pos_left b ha
  have hl : (0 : ℝ) < Nat.lcm a b := by exact_mod_cast Nat.lcm_pos ha hb
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [← Real.log_mul ha'.ne' hb'.ne', ← Real.log_mul hl.ne' hg.ne']
  congr 1
  have h : a * b = Nat.lcm a b * Nat.gcd a b := by rw [mul_comm (Nat.lcm a b), Nat.gcd_mul_lcm]
  exact_mod_cast h

end Holonics.HNN.CrossingsAndFolds
