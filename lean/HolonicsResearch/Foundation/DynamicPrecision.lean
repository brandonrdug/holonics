import Mathlib.NumberTheory.Ostrowski
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Prod
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic
import HolonicsResearch.Foundation.SectionGauge
import HolonicsResearch.Foundation.CarriedRelease
import HolonicsResearch.HNN.GrainRelation
import HolonicsResearch.Geometry.PlaceLedger

/-!
# Dynamic Bit-Field Precision and Tolerance: Ostrowski Cuts, Carried Release, Joint Fibres, and Ziv Widening

Solidifies Holonics' governing precision law (original canon `CLAUDE.md`, `docs/atlas/arithmetic.tsv`
rows `radix.width-is-a-tolerance`, `radix.grain-is-a-relation`, `radix.face-width-from-readers`,
`precision.contact-joint-image`, `prime.register-two-places`, `radix.release-quotient-or-section`,
`radix.two-place-reconstruction`):

> *"No value is exact, and none is stored as a float. Width is dynamic, never arbitrary.
> A grain is a relation between grains: a word's places count from a unit a state of the machine
> holds, and no tolerance or grain is handed in by number."*

This module formally refutes **both** false poles that repeatedly corrupt engineering and theory:

1. **Ostrowski Two-Place Cut Duality** (`ostrowski_complete_places`, `two_place_balance_pow2`,
   `two_place_reconstruct_exact`): invokes Mathlib's `Rat.AbsoluteValue.equiv_real_or_padic`
   directly (closing `PlaceLedger.lean`'s prose-only gap). Every nontrivial place on `ℚ` is either
   archimedean (`|·|_∞`, the float/dyadic tail cut) or `p`-adic (`|·|_p`, the wrapping register cut
   `ℤ/p^w`), and `|·|_∞` is never equivalent to `|·|_p`. Neither an integer register nor a float is
   "the value"; calling fixed-width truncated integer arithmetic `"zero-float exact"` is a category error.
2. **Refutation of False Pole I — Static Fixed-Width Truncation (`Q16`, `W = 2^32`, any fixed `W`)**:
   - `fixed_trunc_not_associative`: for *every* width `W : ℕ`, flooring at `2^(-W)` breaks addition
     associativity.
   - `real_section_not_associative`: extends `SectionGauge.release_not_schedule_free` to any real
     grid `g > 0`.
   - `fixed_trunc_silences_subgrain`: any positive stream below `2^(-W)` is annihilated to `0`
     forever (contrasted with `CarriedRelease.release_keeps_constant_rate`).
   - `fixed_trunc_exp_cliff`: whenever `W < β * τ`, `fixedTrunc W (2^(-(β * τ))) = 0` — directly
     formalizing the blind exponential cliff of `Q16`/`Q4` fixed-point tables.
   - `no_uniform_static_grain`: no fixed width `W` can separate arbitrary distinct real cuts.
3. **Refutation of False Pole II — Unnecessary Static Infinite-Exactness**:
   - `DyadicEnclosure`: dynamic-grain outward interval `[lo * 2^(-grain), hi * 2^(-grain)]`.
   - `receiver_finite_sufficiency`: for any finite receiver cut set `C : Finset ℝ` and `x ∉ C`, a
     *finite* dynamic grain `g` decides every cut identically to exact `ℝ` (exact infinite precision
     buys zero bits of receiver information).
   - `face_code_finite_sufficiency`: lifts `GrainRelation.face_tail_common_mode` directly to any
     code tolerance `ε > 0`.
   - `rational_cut_height_separation`: distinct rationals `x ≠ y` are separated by at least
     `1 / (x.den * y.den)`, giving a deterministic finite stopping grain `g_max` where remaining
     enclosure overlap certifies exact equality.
   - `RelativeWord`, `relativeWord_scale_covariant`, `no_static_grain_scale_invariant`: proves
     `word = unit * count + rest` is scale-covariant when `unit` tracks a live state's spread,
     while no static numeric grain is scale-invariant.
4. **Joint Precision Fibre Transport at Contacts** (`precision.contact-joint-image`):
   - `JointFibre`, `jointFibre_image`, `marginal_destroys_cancellation`: an affine fibre
     `H = {(e, -e)}` transported by `A(x, y) = x + y` collapses to exact zero (`A(H) = {0}`), while
     replacing `H` by independent marginal grains `π₁(H) × π₂(H)` destroys the cancellation completely.
5. **Dynamic Carried-Release + Ziv Oracle Unification** (`radix.face-width-from-readers`):
   - `ConvergentOracle`, `ziv_separates_cut`, `ziv_orders_pair`, `ziv_floor_exact`,
     `ziv_argmax_exact`, `carried_word_decomposes`.

No `sorry`, no custom axioms, no `native_decide`.
-/

set_option autoImplicit false

namespace Holonics.Foundation.DynamicPrecision

open Filter Finset
open scoped Topology

/-! ## Section 1. Ostrowski Two-Place Cut Duality -/

section OstrowskiPlaces

/-- Every nontrivial absolute value on `ℚ` is equivalent to either the real (archimedean) place
or a unique `p`-adic place, and the real place is never equivalent to any `p`-adic place.
Directly closes the Ostrowski link for `prime.register-two-places` and `PlaceLedger`. -/
theorem ostrowski_complete_places (f : AbsoluteValue ℚ ℝ) (hf : f.IsNontrivial) :
    (f ≈ Rat.AbsoluteValue.real ∨ ∃! p, ∃ (_ : Fact p.Prime), f ≈ Rat.AbsoluteValue.padic p) ∧
    ∀ (p : ℕ) [Fact p.Prime], ¬ Rat.AbsoluteValue.real.IsEquiv (Rat.AbsoluteValue.padic p) :=
  ⟨Rat.AbsoluteValue.equiv_real_or_padic f hf,
    fun p _ => Rat.AbsoluteValue.not_real_isEquiv_padic p⟩

/-- Powers of two balance inversely between the 2-adic register cut and the real tail cut. -/
theorem two_place_balance_pow2 (k : ℤ) :
    padicNorm 2 ((2 : ℚ) ^ k) * |(2 : ℚ) ^ k| = 1 :=
  Holonics.HNN.GrainRelation.place_two_cuts k

/-- Two-place reconstruction (`radix.two-place-reconstruction`): an integer within `< 2^w` of a
coarse archimedean reading `a` is reconstructed identically from its `w + 1` low 2-adic bits. -/
theorem two_place_reconstruct_exact (w : ℕ) (x a : ℤ) (h : |x - a| < (2 : ℤ) ^ w) :
    Holonics.Foundation.SectionGauge.intervalSection (2 ^ (w + 1)) (a - (2 : ℤ) ^ w)
      (x : ZMod (2 ^ (w + 1))) = x := by
  have h1 : a - (2 : ℤ) ^ w ≤ x := by linarith [(abs_lt.mp h).1]
  have h2 : x < a - (2 : ℤ) ^ w + ((2 ^ (w + 1) : ℕ) : ℤ) := by
    push_cast
    rw [pow_succ]
    linarith [(abs_lt.mp h).2]
  exact Holonics.Foundation.SectionGauge.intervalSection_reads (m := 2 ^ (w + 1))
    (a - (2 : ℤ) ^ w) x h1 h2

end OstrowskiPlaces

/-! ## Section 2. Refutation of False Pole I (Static Fixed-Width Truncation) -/

section RefuteFixedWidth

/-- Static fixed-point floor truncation at width `W` bits below the binary point (e.g., `Q16` at
`W = 16`, or `W = 32` for fixed `2^32` slots). Discards remainders silently. -/
noncomputable def fixedTrunc (W : ℕ) (x : ℝ) : ℝ :=
  (⌊(2 : ℝ) ^ W * x⌋ : ℝ) / (2 : ℝ) ^ W

/-- Real-grain floor section `ρ_g(x) = g * ⌊x / g⌋` for any grain `g > 0`. -/
noncomputable def realSection (g x : ℝ) : ℝ :=
  g * (⌊x / g⌋ : ℝ)

lemma realSection_eq_fixedTrunc (W : ℕ) (x : ℝ) :
    realSection ((2 : ℝ) ^ (-(W : ℤ))) x = fixedTrunc W x := by
  unfold realSection fixedTrunc
  rw [zpow_neg, zpow_natCast, div_inv_eq_mul, mul_comm x, inv_mul_eq_div]

/-- **Refutation 1a (`real_section_not_associative`):** For every grain `g > 0`, per-step floor
release destroys addition associativity (extending `SectionGauge.release_not_schedule_free` to `ℝ`). -/
theorem real_section_not_associative {g : ℝ} (hg : 0 < g) :
    ∃ x y z : ℝ,
      realSection g (realSection g (x + y) + z) ≠
      realSection g (x + realSection g (y + z)) := by
  refine ⟨g / 2, g / 2, 0, ?_⟩
  have hhalf : (g / 2) / g = (1 : ℝ) / 2 := by field_simp [hg.ne']
  have hfl_half : ⌊(1 : ℝ) / 2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩
  have h1 : (g / 2 + g / 2) / g = 1 := by field_simp [hg.ne']; ring
  have hfl_one : ⌊(1 : ℝ)⌋ = 1 := Int.floor_one
  unfold realSection
  simp only [add_zero, h1, hhalf, hfl_one, hfl_half, Int.cast_one, Int.cast_zero,
    mul_one, mul_zero, div_self hg.ne']
  exact hg.ne'

/-- **Refutation 1b (`fixed_trunc_not_associative`):** No fixed bit-width `W` (including `Q16` and
`W = 32`) has associative truncated addition. -/
theorem fixed_trunc_not_associative (W : ℕ) :
    ∃ x y z : ℝ,
      fixedTrunc W (fixedTrunc W (x + y) + z) ≠
      fixedTrunc W (x + fixedTrunc W (y + z)) := by
  have hg : (0 : ℝ) < (2 : ℝ) ^ (-(W : ℤ)) := zpow_pos (by norm_num) _
  rcases real_section_not_associative hg with ⟨x, y, z, hne⟩
  exact ⟨x, y, z, by simpa only [realSection_eq_fixedTrunc] using hne⟩

/-- **Refutation 1c (`fixed_trunc_silences_subgrain`):** Any non-negative stream whose per-step
mass lies strictly below `2^(-W)` is silently annihilated to exact `0` at every length `n` under
uncarried fixed-width truncation (whereas `CarriedRelease.release_keeps_constant_rate` preserves it). -/
theorem fixed_trunc_silences_subgrain (W : ℕ) {x : ℝ} (h0 : 0 ≤ x)
    (hx : x < (2 : ℝ) ^ (-(W : ℤ))) (n : ℕ) :
    (List.replicate n x).foldl (fun acc t => fixedTrunc W (acc + t)) 0 = 0 := by
  have hstep : fixedTrunc W (0 + x) = 0 := by
    unfold fixedTrunc
    rw [zero_add]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ W := pow_pos (by norm_num) W
    have hlt : (2 : ℝ) ^ W * x < 1 := by
      have hmul := mul_lt_mul_of_pos_left hx hpow
      rwa [zpow_neg, zpow_natCast, mul_inv_cancel₀ hpow.ne'] at hmul
    have hfl : ⌊(2 : ℝ) ^ W * x⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨mul_nonneg hpow.le h0, hlt⟩
    rw [hfl, Int.cast_zero, zero_div]
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ, List.foldl_cons, hstep]
      exact ih

/-- **Refutation 1d (`fixed_trunc_exp_cliff`):** At any fixed width `W`, exponential decay
`2^(-(β * τ))` hits an exact zero cliff whenever `β * τ > W` (formalizing `geom_audit.c`'s
`pow2_neg_q4` cliff at `β * τ ≥ 16`). -/
theorem fixed_trunc_exp_cliff (W : ℕ) {β τ : ℝ} (h : (W : ℝ) < β * τ) :
    fixedTrunc W ((2 : ℝ) ^ (-(β * τ))) = 0 := by
  unfold fixedTrunc
  have hpow : (0 : ℝ) < (2 : ℝ) ^ W := pow_pos (by norm_num) W
  have hprod : (2 : ℝ) ^ W * (2 : ℝ) ^ (-(β * τ)) = (2 : ℝ) ^ ((W : ℝ) - β * τ) := by
    rw [← Real.rpow_natCast (2 : ℝ) W, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]
  have hlt : (2 : ℝ) ^ W * (2 : ℝ) ^ (-(β * τ)) < 1 := by
    rw [hprod]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr h)
  have hnn : 0 ≤ (2 : ℝ) ^ W * (2 : ℝ) ^ (-(β * τ)) :=
    mul_nonneg hpow.le (Real.rpow_nonneg (by norm_num) _)
  have hfl : ⌊(2 : ℝ) ^ W * (2 : ℝ) ^ (-(β * τ))⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨hnn, hlt⟩
  rw [hfl, Int.cast_zero, zero_div]

/-- **Refutation 1e (`no_uniform_static_grain`):** No fixed bit-width `W` can separate all distinct
real values. -/
theorem no_uniform_static_grain (W : ℕ) :
    ∃ x y : ℝ, x < y ∧ fixedTrunc W x = fixedTrunc W y := by
  refine ⟨0, (2 : ℝ) ^ (-(W : ℤ)) / 2, by positivity, ?_⟩
  have hpow : (0 : ℝ) < (2 : ℝ) ^ W := pow_pos (by norm_num) W
  have hhalf : (2 : ℝ) ^ W * ((2 : ℝ) ^ (-(W : ℤ)) / 2) = 1 / 2 := by
    rw [zpow_neg, zpow_natCast, mul_div_assoc', mul_inv_cancel₀ hpow.ne']
  unfold fixedTrunc
  rw [mul_zero, Int.floor_zero, Int.cast_zero, zero_div, hhalf]
  have hfl : ⌊(1 : ℝ) / 2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hfl, Int.cast_zero, zero_div]

end RefuteFixedWidth

/-! ## Section 3. Refutation of False Pole II (Dynamic Receiver Sufficiency & Relative Grain) -/

section ReceiverSufficiency

/-- A dynamic-grain dyadic enclosure `[lo * 2^(-grain), hi * 2^(-grain)]` (`lo ≤ hi`).
The bit-field width `grain` is never fixed in advance; it widens on demand from receiver cuts. -/
structure DyadicEnclosure where
  lo : ℤ
  hi : ℤ
  grain : ℕ
  hle : lo ≤ hi

namespace DyadicEnclosure

noncomputable def loVal (E : DyadicEnclosure) : ℝ :=
  (E.lo : ℝ) * (2 : ℝ) ^ (-(E.grain : ℤ))

noncomputable def hiVal (E : DyadicEnclosure) : ℝ :=
  (E.hi : ℝ) * (2 : ℝ) ^ (-(E.grain : ℤ))

def mem (x : ℝ) (E : DyadicEnclosure) : Prop :=
  E.loVal ≤ x ∧ x ≤ E.hiVal

noncomputable def width (E : DyadicEnclosure) : ℝ :=
  E.hiVal - E.loVal

theorem loVal_le_hiVal (E : DyadicEnclosure) : E.loVal ≤ E.hiVal := by
  unfold loVal hiVal
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(E.grain : ℤ)) := (zpow_pos (by norm_num) _).le
  exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr E.hle) hpos

theorem width_nonneg (E : DyadicEnclosure) : 0 ≤ E.width :=
  sub_nonneg.mpr E.loVal_le_hiVal

/-- Outward rounding of any real interval `[l, u]` (`l ≤ u`) onto grain `g` gives a sound
`DyadicEnclosure` whose width is bounded by `(u - l) + 2 * 2^(-g)`. -/
noncomputable def roundOut (l u : ℝ) (hlu : l ≤ u) (g : ℕ) : DyadicEnclosure where
  lo := ⌊(2 : ℝ) ^ g * l⌋
  hi := ⌈(2 : ℝ) ^ g * u⌉
  grain := g
  hle := by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ g := pow_pos (by norm_num) g
    have hmul : (2 : ℝ) ^ g * l ≤ (2 : ℝ) ^ g * u := mul_le_mul_of_nonneg_left hlu hpow.le
    exact_mod_cast (Int.floor_le ((2 : ℝ) ^ g * l)).trans (hmul.trans (Int.le_ceil _))

theorem roundOut_sound {l u x : ℝ} (hlx : l ≤ x) (hxu : x ≤ u) (g : ℕ) :
    (roundOut l u (hlx.trans hxu) g).mem x := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ g := pow_pos (by norm_num) g
  have hinv : (0 : ℝ) < (2 : ℝ) ^ (-(g : ℤ)) := zpow_pos (by norm_num) _
  constructor
  · unfold roundOut loVal
    have hfl : (⌊(2 : ℝ) ^ g * l⌋ : ℝ) ≤ (2 : ℝ) ^ g * l := Int.floor_le _
    calc (⌊(2 : ℝ) ^ g * l⌋ : ℝ) * (2 : ℝ) ^ (-(g : ℤ))
        ≤ ((2 : ℝ) ^ g * l) * (2 : ℝ) ^ (-(g : ℤ)) := mul_le_mul_of_nonneg_right hfl hinv.le
      _ = l := by rw [zpow_neg, zpow_natCast]; field_simp [hpow.ne']
      _ ≤ x := hlx
  · unfold roundOut hiVal
    have hce : (2 : ℝ) ^ g * u ≤ (⌈(2 : ℝ) ^ g * u⌉ : ℝ) := Int.le_ceil _
    calc x ≤ u := hxu
      _ = ((2 : ℝ) ^ g * u) * (2 : ℝ) ^ (-(g : ℤ)) := by
          rw [zpow_neg, zpow_natCast]; field_simp [hpow.ne']
      _ ≤ (⌈(2 : ℝ) ^ g * u⌉ : ℝ) * (2 : ℝ) ^ (-(g : ℤ)) :=
          mul_le_mul_of_nonneg_right hce hinv.le

end DyadicEnclosure

/-- **Refutation 2a (`receiver_finite_sufficiency`):** Away from a finite set of receiver decision
cuts `C : Finset ℝ`, a *finite* dynamic grain `g` suffices to decide every cut identically to
exact `ℝ`: exact infinite precision supplies zero additional bits to the receiver. -/
theorem receiver_finite_sufficiency {C : Finset ℝ} {x : ℝ} (hx : ∀ c ∈ C, x ≠ c) :
    ∃ g : ℕ, ∀ E : DyadicEnclosure, E.mem x → E.width < (2 : ℝ) ^ (-(g : ℤ)) →
      ∀ c ∈ C, (E.hiVal < c ∨ c < E.loVal) := by
  by_cases hC : C.Nonempty
  · let dists := C.image (fun c => |x - c|)
    have hd_ne : dists.Nonempty := hC.image _
    let δ := dists.min' hd_ne
    have hδ_pos : 0 < δ := by
      have hmem : δ ∈ dists := Finset.min'_mem dists hd_ne
      rcases Finset.mem_image.mp hmem with ⟨c, hcC, hceq⟩
      rw [← hceq]
      exact abs_pos.mpr (sub_ne_zero.mpr (hx c hcC))
    obtain ⟨g, hg⟩ : ∃ g : ℕ, (2 : ℝ) ^ (-(g : ℤ)) ≤ δ := by
      obtain ⟨g, hg⟩ := exists_nat_gt (1 / δ)
      refine ⟨g, ?_⟩
      have hpow : (2 : ℝ) ^ g > (g : ℝ) := by
        exact_mod_cast Nat.lt_two_pow_self (n := g)
      have h1 : 1 / δ < (2 : ℝ) ^ g := hg.trans hpow
      rw [zpow_neg, zpow_natCast]
      have hinv := inv_le_inv₀ (pow_pos (by norm_num : (0 : ℝ) < 2) g) (by positivity : 0 < 1 / δ)
      rw [one_div, inv_inv] at hinv
      exact hinv.mpr (by simpa [one_div] using h1.le)
    refine ⟨g, fun E hEx hEw c hcC => ?_⟩
    have hδc : δ ≤ |x - c| := Finset.min'_le dists |x - c| (Finset.mem_image_of_mem _ hcC)
    have hlt : E.width < |x - c| := hEw.trans_le (hg.trans hδc)
    unfold DyadicEnclosure.width at hlt
    rcases lt_or_gt_of_ne (hx c hcC) with hxc | hcx
    · left
      have habs : |x - c| = c - x := by rw [abs_of_neg (sub_neg.mpr hxc)]; ring
      rw [habs] at hlt
      linarith [hEx.1]
    · right
      have habs : |x - c| = x - c := abs_of_pos (sub_pos.mpr hcx)
      rw [habs] at hlt
      linarith [hEx.2]
  · rw [Finset.not_nonempty_iff_eq_empty] at hC
    exact ⟨0, fun _ _ _ c hc => by rw [hC] at hc; cases hc⟩

/-- **Refutation 2b (`face_code_finite_sufficiency`):** Any unread tail within `ε / 2` of a common
offset `c` moves every receiving face's code length by at most `ε`, regardless of `c`. -/
theorem face_code_finite_sufficiency {ι : Type*} [Fintype ι] [Nonempty ι]
    (z z' : ι → ℝ) (ε c : ℝ) (h : ∀ b, |z' b - z b - c| ≤ ε / 2) (a : ι) :
    |Real.log (Real.exp (z' a) / ∑ b, Real.exp (z' b)) -
     Real.log (Real.exp (z a) / ∑ b, Real.exp (z b))| ≤ ε := by
  have key := Holonics.HNN.GrainRelation.face_tail_common_mode z z' (ε / 2) c h a
  linarith

/-- **Refutation 2c (`rational_cut_height_separation`):** Distinct rationals `x ≠ y` are separated
by at least `1 / (x.den * y.den)`. Thus any dynamic Ziv loop comparing rationals of bounded
denominators has a deterministic finite stopping grain certifying exact equality on overlap. -/
theorem rational_cut_height_separation {x y : ℚ} (hne : x ≠ y) :
    (1 : ℝ) / ((x.den : ℝ) * (y.den : ℝ)) ≤ |(x : ℝ) - (y : ℝ)| := by
  have hneR : (x : ℝ) - (y : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hxd : (0 : ℝ) < (x.den : ℝ) := by exact_mod_cast x.pos
  have hyd : (0 : ℝ) < (y.den : ℝ) := by exact_mod_cast y.pos
  have hint : (x.num : ℤ) * (y.den : ℤ) - (y.num : ℤ) * (x.den : ℤ) ≠ 0 := by
    intro h0
    apply hne
    have hxy : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    have hyy : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
    have hx0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.pos.ne'
    have hy0 : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.pos.ne'
    rw [hxy, hyy, div_eq_div_iff hx0 hy0]
    exact_mod_cast sub_eq_zero.mp h0
  have habs_ge : (1 : ℝ) ≤ |((x.num : ℤ) * (y.den : ℤ) - (y.num : ℤ) * (x.den : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hint
  have hcast : ((x : ℝ) - (y : ℝ)) * ((x.den : ℝ) * (y.den : ℝ)) =
      ((x.num : ℤ) * (y.den : ℤ) - (y.num : ℤ) * (x.den : ℤ) : ℝ) := by
    have hxR : (x : ℝ) = (x.num : ℝ) / (x.den : ℝ) := by
      exact_mod_cast (Rat.num_div_den x).symm
    have hyR : (y : ℝ) = (y.num : ℝ) / (y.den : ℝ) := by
      exact_mod_cast (Rat.num_div_den y).symm
    rw [hxR, hyR]
    field_simp [hxd.ne', hyd.ne']
    push_cast
    ring
  rw [div_le_iff₀ (mul_pos hxd hyd)]
  calc (1 : ℝ)
      ≤ |((x.num : ℤ) * (y.den : ℤ) - (y.num : ℤ) * (x.den : ℤ) : ℝ)| := habs_ge
    _ = |((x : ℝ) - (y : ℝ)) * ((x.den : ℝ) * (y.den : ℝ))| := by rw [hcast]
    _ = |(x : ℝ) - (y : ℝ)| * ((x.den : ℝ) * (y.den : ℝ)) := by
        rw [abs_mul, abs_of_pos (mul_pos hxd hyd)]

/-- **Relative-grain word (`radix.grain-is-a-relation`):** `word = unit * count + rest`, where
`unit > 0` is held by a live state (e.g., a store's standing spread), `count` is the integer above
the unit, and `rest` is kept in the carried integrator (`|rest| ≤ unit / 2`). -/
structure RelativeWord where
  unit : ℝ
  hunit : 0 < unit
  count : ℤ
  rest : ℝ
  hrest_lo : -(unit / 2) ≤ rest
  hrest_hi : rest < unit / 2

noncomputable def RelativeWord.value (w : RelativeWord) : ℝ :=
  w.unit * (w.count : ℝ) + w.rest

/-- Scaling a state by `λ > 0` scales `unit` and `rest` together while keeping `count` — and hence
its bit-field width — completely invariant. -/
def RelativeWord.scale (w : RelativeWord) (lam : ℝ) (hlam : 0 < lam) : RelativeWord where
  unit := lam * w.unit
  hunit := mul_pos hlam w.hunit
  count := w.count
  rest := lam * w.rest
  hrest_lo := by
    have := mul_le_mul_of_nonneg_left w.hrest_lo hlam.le
    linarith
  hrest_hi := by
    have := mul_lt_mul_of_pos_left w.hrest_hi hlam
    linarith

theorem relativeWord_scale_covariant (w : RelativeWord) {lam : ℝ} (hlam : 0 < lam) :
    (w.scale lam hlam).value = lam * w.value ∧ (w.scale lam hlam).count = w.count := by
  refine ⟨?_, rfl⟩
  unfold RelativeWord.value RelativeWord.scale
  ring

/-- Conversely, no static numeric grain `u > 0` can keep `⌊λ x / u⌋` invariant under rescaling `λ`. -/
theorem no_static_grain_scale_invariant {u x : ℝ} (hu : 0 < u) (hx : 0 < x) :
    ∃ lam : ℝ, 0 < lam ∧ ⌊(lam * x) / u⌋ ≠ ⌊x / u⌋ := by
  refine ⟨(2 * u) / x + 1, by positivity, ?_⟩
  have hdiff : ((2 * u / x + 1) * x) / u = x / u + 2 := by field_simp [hx.ne', hu.ne']; ring
  rw [hdiff]
  have h2 : (⌊x / u⌋ : ℝ) < (⌊x / u + 2⌋ : ℝ) := by
    have := Int.lt_floor_add_one (x / u + 2)
    linarith [Int.floor_le (x / u)]
  exact_mod_cast h2.ne'

end ReceiverSufficiency

/-! ## Section 4. Joint Precision Fibre Transport (`precision.contact-joint-image`) -/

section JointFibre

/-- An affine precision fibre `center + fibre` inside an `R`-module `M`. -/
structure JointFibre (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] where
  center : M
  fibre : Submodule R M

def JointFibre.carrier {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (F : JointFibre R M) : Set M :=
  { y | y - F.center ∈ F.fibre }

/-- Transporting a joint precision fibre through a linear contact `A : M →ₗ[R] N` preserves exact
joint correlations: `A(x + H) = A x + A H`. -/
def JointFibre.map {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (A : M →ₗ[R] N) (F : JointFibre R M) : JointFibre R N where
  center := A F.center
  fibre := F.fibre.map A

theorem jointFibre_image {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (A : M →ₗ[R] N) (F : JointFibre R M) :
    A '' F.carrier = (F.map A).carrier := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    change A y - A F.center ∈ F.fibre.map A
    rw [← map_sub]
    exact Submodule.mem_map_of_mem hy
  · intro hz
    rcases Submodule.mem_map.mp hz with ⟨h, hh, hAh⟩
    refine ⟨F.center + h, ?_, ?_⟩
    · change F.center + h - F.center ∈ F.fibre
      simpa using hh
    · rw [map_add, hAh]
      change A F.center + (z - A F.center) = z
      abel

/-- **Marginalization destroys cancellation (`precision.contact-joint-image`):**
For the anti-correlated fibre `H = {(e, -e) | e ∈ ℝ}` and contact `A(x, y) = x + y`,
the joint image `A(H)` is identically `{0}` (exact cancellation!), whereas taking independent
marginal fibres `π₁(H) × π₂(H)` produces all of `ℝ` (complete precision loss). -/
theorem marginal_destroys_cancellation :
    let A : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
    let H : Submodule ℝ (ℝ × ℝ) := LinearMap.ker A
    let Hmarg : Submodule ℝ (ℝ × ℝ) :=
      (H.map (LinearMap.fst ℝ ℝ ℝ)).prod (H.map (LinearMap.snd ℝ ℝ ℝ))
    H.map A = ⊥ ∧ Hmarg.map A = ⊤ := by
  dsimp only
  set A : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
  set H : Submodule ℝ (ℝ × ℝ) := LinearMap.ker A
  set Hmarg : Submodule ℝ (ℝ × ℝ) :=
    (H.map (LinearMap.fst ℝ ℝ ℝ)).prod (H.map (LinearMap.snd ℝ ℝ ℝ))
  constructor
  · rw [Submodule.eq_bot_iff]
    intro z hz
    rcases Submodule.mem_map.mp hz with ⟨p, hp, rfl⟩
    exact LinearMap.mem_ker.mp hp
  · rw [Submodule.eq_top_iff']
    intro z
    refine Submodule.mem_map.mpr ⟨(z, 0), ?_, by simp [A]⟩
    refine Submodule.mem_prod.mpr ⟨?_, ?_⟩
    · exact Submodule.mem_map.mpr ⟨(z, -z), by simp [H, A], rfl⟩
    · exact Submodule.mem_map.mpr ⟨(0, 0), by simp [H, A], rfl⟩

end JointFibre

/-! ## Section 5. Dynamic Carried-Release + Ziv Oracle Unification -/

section ZivOracles

/-- A dynamic precision navigator (`ConvergentOracle x`) produces sound `DyadicEnclosure`s whose
widths tend to `0` as the requested resolution `k` increases. -/
structure ConvergentOracle (x : ℝ) where
  eval : ℕ → DyadicEnclosure
  sound : ∀ k, (eval k).mem x
  shrink : Tendsto (fun k => (eval k).width) atTop (𝓝 0)

/-- **Ziv Cut Separation (`radix.face-width-from-readers`):** For any threshold `c ≠ x`, dynamic
widening halts at a finite step `k` with the enclosure strictly on one side of `c`. -/
theorem ziv_separates_cut {x c : ℝ} (hxc : x ≠ c) (O : ConvergentOracle x) :
    ∃ k : ℕ, (O.eval k).hiVal < c ∨ c < (O.eval k).loVal := by
  have hpos : 0 < |x - c| := abs_pos.mpr (sub_ne_zero.mpr hxc)
  have hev := (Metric.tendsto_atTop.mp O.shrink) |x - c| hpos
  rcases hev with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hdist := hk k le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (O.eval k).width_nonneg] at hdist
  unfold DyadicEnclosure.width at hdist
  have hmem := O.sound k
  rcases lt_or_gt_of_ne hxc with hlt | hgt
  · left
    have habs : |x - c| = c - x := by rw [abs_of_neg (sub_neg.mpr hlt)]; ring
    rw [habs] at hdist
    linarith [hmem.1]
  · right
    have habs : |x - c| = x - c := abs_of_pos (sub_pos.mpr hgt)
    rw [habs] at hdist
    linarith [hmem.2]

/-- **Ziv Pairwise Ordering:** Two convergent oracles for distinct reals `x ≠ y` separate at a
finite resolution `k`. -/
theorem ziv_orders_pair {x y : ℝ} (hxy : x ≠ y)
    (Ox : ConvergentOracle x) (Oy : ConvergentOracle y) :
    ∃ k : ℕ, (Ox.eval k).hiVal < (Oy.eval k).loVal ∨ (Oy.eval k).hiVal < (Ox.eval k).loVal := by
  have hpos : 0 < |x - y| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hxy))
  rcases Metric.tendsto_atTop.mp Ox.shrink (|x - y| / 2) hpos with ⟨kx, hkx⟩
  rcases Metric.tendsto_atTop.mp Oy.shrink (|x - y| / 2) hpos with ⟨ky, hky⟩
  let k := max kx ky
  refine ⟨k, ?_⟩
  have hdx := hkx k (le_max_left _ _)
  have hdy := hky k (le_max_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Ox.eval k).width_nonneg] at hdx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Oy.eval k).width_nonneg] at hdy
  unfold DyadicEnclosure.width at hdx hdy
  have hmx := Ox.sound k
  have hmy := Oy.sound k
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · left
    have habs : |x - y| = y - x := by rw [abs_of_neg (sub_neg.mpr hlt)]; ring
    rw [habs] at hdx hdy
    linarith [hmx.1, hmy.2]
  · right
    have habs : |x - y| = x - y := abs_of_pos (sub_pos.mpr hgt)
    rw [habs] at hdx hdy
    linarith [hmx.2, hmy.1]

/-- **Ziv Exact Floor:** Away from integers, dynamic widening halts at finite `k` where both
endpoints share the exact floor `⌊x⌋`. -/
theorem ziv_floor_exact {x : ℝ} (hx : ∀ z : ℤ, x ≠ (z : ℝ)) (O : ConvergentOracle x) :
    ∃ k : ℕ, ⌊(O.eval k).loVal⌋ = ⌊(O.eval k).hiVal⌋ ∧ ⌊(O.eval k).loVal⌋ = ⌊x⌋ := by
  let a : ℤ := ⌊x⌋
  have ha1 : (a : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (hx a).symm
  have ha2 : x < (a : ℝ) + 1 := Int.lt_floor_add_one x
  have hpos : 0 < min (x - (a : ℝ)) ((a : ℝ) + 1 - x) :=
    lt_min (sub_pos.mpr ha1) (sub_pos.mpr ha2)
  rcases Metric.tendsto_atTop.mp O.shrink _ hpos with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hdist := hk k le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (O.eval k).width_nonneg] at hdist
  unfold DyadicEnclosure.width at hdist
  have hmem := O.sound k
  have hlo_ge : (a : ℝ) ≤ (O.eval k).loVal := by
    linarith [(lt_min_iff.mp hdist).1, hmem.2]
  have hhi_lt : (O.eval k).hiVal < (a : ℝ) + 1 := by
    linarith [(lt_min_iff.mp hdist).2, hmem.1]
  have hfl_lo : ⌊(O.eval k).loVal⌋ = a :=
    Int.floor_eq_iff.mpr ⟨hlo_ge, hmem.1.trans_lt ha2⟩
  have hfl_hi : ⌊(O.eval k).hiVal⌋ = a :=
    Int.floor_eq_iff.mpr ⟨ha1.le.trans hmem.2, hhi_lt⟩
  exact ⟨hfl_lo.trans hfl_hi.symm, hfl_lo⟩

/-- **Ziv Exact Argmax:** Given a finite set of competing scores with a unique strict winner `i₀`,
dynamic widening separates `i₀` from every rival `j ≠ i₀` at a single finite resolution `k`. -/
theorem ziv_argmax_exact {ι : Type*} [Fintype ι] (f : ι → ℝ) (i₀ : ι)
    (huniq : ∀ j, j ≠ i₀ → f j < f i₀) (O : ∀ i, ConvergentOracle (f i)) :
    ∃ k : ℕ, ∀ j, j ≠ i₀ → ((O j).eval k).hiVal < ((O i₀).eval k).loVal := by
  have hpair : ∀ j : ι, ∃ k : ℕ, ∀ m ≥ k, j ≠ i₀ → ((O j).eval m).hiVal < ((O i₀).eval m).loVal := by
    intro j
    by_cases hj : j = i₀
    · exact ⟨0, fun _ _ hne => absurd hj hne⟩
    · have hgap : 0 < (f i₀ - f j) / 2 := half_pos (sub_pos.mpr (huniq j hj))
      rcases Metric.tendsto_atTop.mp (O j).shrink _ hgap with ⟨kj, hkj⟩
      rcases Metric.tendsto_atTop.mp (O i₀).shrink _ hgap with ⟨ki, hki⟩
      refine ⟨max kj ki, fun m hm _ => ?_⟩
      have hdj := hkj m ((le_max_left _ _).trans hm)
      have hdi := hki m ((le_max_right _ _).trans hm)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ((O j).eval m).width_nonneg] at hdj
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ((O i₀).eval m).width_nonneg] at hdi
      unfold DyadicEnclosure.width at hdj hdi
      linarith [((O j).sound m).1, ((O i₀).sound m).2]
  choose k_of hk_of using hpair
  refine ⟨Finset.univ.sup k_of, fun j hj => hk_of j _ (Finset.le_sup (Finset.mem_univ j)) hj⟩

/-- Every real value decomposes uniquely into a `RelativeWord` (`unit * count + rest`) at any
positive unit `u > 0`, with balanced carried remainder `rest ∈ [-u/2, u/2)`. -/
theorem carried_word_decomposes (u : ℝ) (hu : 0 < u) (x : ℝ) :
    ∃ w : RelativeWord, w.unit = u ∧ w.value = x := by
  let q : ℤ := ⌊x / u + 1 / 2⌋
  let r : ℝ := x - u * (q : ℝ)
  have hlo : -(u / 2) ≤ r := by
    have hle : (q : ℝ) ≤ x / u + 1 / 2 := Int.floor_le (x / u + 1 / 2)
    have hmul : u * ((q : ℝ) - 1 / 2) ≤ u * (x / u) := by
      have : (q : ℝ) - 1 / 2 ≤ x / u := by linarith
      exact mul_le_mul_of_nonneg_left this hu.le
    have hux : u * (x / u) = x := mul_div_cancel₀ x hu.ne'
    linarith
  have hhi : r < u / 2 := by
    have hmul : u * (x / u) < u * ((q : ℝ) + 1 / 2) := by
      have hlt2 : x / u + 1 / 2 < (q : ℝ) + 1 := Int.lt_floor_add_one _
      have : x / u < (q : ℝ) + 1 / 2 := by linarith
      exact mul_lt_mul_of_pos_left this hu
    have hux : u * (x / u) = x := mul_div_cancel₀ x hu.ne'
    linarith
  refine ⟨⟨u, hu, q, r, hlo, hhi⟩, rfl, ?_⟩
  unfold RelativeWord.value
  ring

end ZivOracles

end Holonics.Foundation.DynamicPrecision
