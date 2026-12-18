import Mathlib.Tactic
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# When do all the cues matter?

A local clock dates a simultaneous set of observations together. On a
Boolean cube, the contrast missed by every sum of strict subfamilies is
the top Walsh coefficient. The geometry seen by the receiver depends on
the budget of each configuration, even though this functional does not.
All arithmetic below can be carried out over the rationals.
-/

namespace Holonics.Prerequisites

open Finset

section Dates

/-- Zero is no observation. Turn one is the first observed comparison. -/
def cutoff (t : ℕ) := t - t.size

theorem monotone_cutoff : Monotone cutoff := by
  apply monotone_nat_of_le_succ
  intro t
  have step : (t+1).size ≤ t.size+1 := by
    rw [Nat.size_le,pow_succ]
    have := Nat.lt_size_self t
    omega
  unfold cutoff
  omega

/-- A local bit drops out only when it is old or is written again.
In particular the width rising cannot resurrect an absent observation. -/
theorem no_return {u t d : ℕ} (hut : u ≤ t) (hd : d ≤ cutoff u) : d ≤ cutoff t :=
  hd.trans (monotone_cutoff hut)

/-- What the field stores, newest receipt at each address. -/
def visible (t d : ℕ) := if cutoff t < d then d else 0

/-- Reading the compact field suffices for the strict interval test,
even after the last report of the target has fallen out of that field.
Simultaneous reports cannot supply each other's new interval. -/
theorem age_test (t target source : ℕ) :
    visible t target < visible t source ↔ max (cutoff t) target < source := by
  unfold visible
  split_ifs <;> omega

end Dates

section Contrast
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Signal (I : Type*) := (I → Bool) → ℚ

def tone (x : Bool) : ℚ := if x then -1 else 1

theorem tone_sq (x : Bool) : tone x * tone x = 1 := by cases x <;> norm_num [tone]

def voice (s : Finset I) (x : I → Bool) : ℚ := ∏ i ∈ s, tone (x i)

def contrast (f : Signal I) := ∑ x, voice univ x * f x

omit [Fintype I] [DecidableEq I] in
theorem voice_sq (s : Finset I) (x : I → Bool) : voice s x * voice s x = 1 := by
  simp only [voice,← prod_mul_distrib,tone_sq,prod_const_one]

def flip (i : I) : Equiv.Perm (I → Bool) where
  toFun x j := if j = i then !(x j) else x j
  invFun x j := if j = i then !(x j) else x j
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]

theorem flips (i : I) (x : I → Bool) :
    voice univ (flip i x) = - voice univ x := by
  have at_i : ∀ j, tone (flip i x j) = (if j = i then (-1:ℚ) else 1) * tone (x j) := by
    intro j
    by_cases h : j = i
    · subst j
      simp only [flip,Equiv.coe_fn_mk]
      cases x i <;> norm_num [tone]
    · simp [flip,h]
  simp only [voice,at_i,prod_mul_distrib]
  simp

/-- A term may be an arbitrary nonlinear function of its own inputs. -/
def Uses (s : Finset I) (f : Signal I) : Prop :=
  ∀ x y : I → Bool, (∀ i ∈ s, x i = y i) → f x = f y

theorem omitted {s : Finset I} {f : Signal I} (hs : s ≠ univ) (h : Uses s f) :
    contrast f = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, i ∉ s := by
    by_contra! h'
    exact hs (by ext j; simp [h' j])
  have e (x : I → Bool) : f (flip i x) = f x := by
    apply h
    intro j hj
    have ne : j ≠ i := by rintro rfl; contradiction
    simp [flip,ne]
  have z := Equiv.sum_comp (flip i) (fun x => voice univ x * f x)
  simp only [flips,e,neg_mul,sum_neg_distrib] at z
  unfold contrast
  linarith

omit [DecidableEq I] in
/-- The orthogonality relation, summed over the possible subfamilies. -/
theorem resolution (x y : I → Bool) :
    (∑ s ∈ (univ : Finset I).powerset, voice s x * voice s y) =
    if x = y then (2:ℚ)^Fintype.card I else 0 := by
  simp only [voice,← prod_mul_distrib,← prod_one_add]
  split
  next h =>
    subst y
    simp [tone_sq,one_add_one_eq_two]
  next h =>
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp_all [tone]

theorem synthesise (f : Signal I) (x : I → Bool) :
    (∑ s ∈ (univ : Finset I).powerset, voice s x * ∑ y, voice s y * f y) =
    2^Fintype.card I * f x := by
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,resolution]
  simp

/-- All sums of functions that each omit at least one input. -/
def Lower (f : Signal I) : Prop :=
  ∃ g : Finset I → Signal I, (∀ s, Uses s (g s)) ∧
    ∀ x, f x = ∑ s ∈ (univ : Finset I).powerset.erase univ, g s x

theorem lower_iff (f : Signal I) : Lower f ↔ contrast f = 0 := by
  constructor
  · rintro ⟨g,hg,h⟩
    unfold contrast
    simp_rw [h,mul_sum]
    rw [sum_comm]
    exact sum_eq_zero (fun s hs => omitted (mem_erase.mp hs).1 (hg s))
  intro h
  let D : ℚ := 2^Fintype.card I
  have hd : D ≠ 0 := by unfold D; positivity
  let a (s : Finset I) := ∑ y, voice s y * f y
  refine ⟨fun s x => voice s x * a s / D,?_,?_⟩
  · intro s x y e
    have hv : voice s x = voice s y := prod_congr rfl (fun i hi => by rw [e i hi])
    exact congrArg (fun q => q * a s / D) hv
  intro x
  rw [← sum_div]
  have z : a univ = 0 := h
  have j := synthesise f x
  change (∑ s ∈ (univ : Finset I).powerset, voice s x * a s) = D * f x at j
  rw [← add_sum_erase _ _ (mem_powerset.mpr (Subset.rfl))] at j
  rw [z,mul_zero,zero_add] at j
  rw [j]
  field_simp

/-- Without any one configuration, its unconstrained value can absorb
the entire interaction. Even arbitrarily many repetitions of all the
other configurations cannot force a joint term. -/
theorem missing_corner (f : Signal I) (x : I → Bool) :
    ∃ g, Lower g ∧ ∀ y, y ≠ x → g y = f y := by
  let g : Signal I := fun y =>
    f y - if x = y then voice univ x * contrast f else 0
  refine ⟨g,(lower_iff _).mpr ?_,?_⟩
  · have k : contrast g =
        contrast f - voice univ x * (voice univ x * contrast f) := by
      simp only [contrast,g,mul_sub,sum_sub_distrib]
      simp
    rw [k,← mul_assoc,voice_sq,one_mul,sub_self]
  · intro y hy
    simp [g,Ne.symm hy]

theorem all_cues : contrast (voice (univ : Finset I)) = (2:ℚ)^Fintype.card I := by
  simp [contrast,voice_sq]

end Contrast

section Budget
variable {I : Type*} [Fintype I] [DecidableEq I]

def inverseMass (w : Signal I) := ∑ x, 1 / w x

def cost (w f g : Signal I) := ∑ x, w x * (f x - g x)^2

/-- The functional is the same at every budget. Its representing
direction at the receiver is scaled by the reciprocal budget. -/
def dual (w : Signal I) : Signal I := fun x => voice univ x / w x

def project (w f : Signal I) : Signal I :=
  fun x => f x - contrast f / inverseMass w * dual w x

variable {w : Signal I} (hw : ∀ x, 0 < w x)
include hw

theorem positive : 0 < inverseMass w :=
  sum_pos (fun x _ => one_div_pos.mpr (hw x)) univ_nonempty

theorem representation (f : Signal I) :
    (∑ x, w x * dual w x * f x) = contrast f := by
  apply sum_congr rfl
  intro x _
  simp only [dual]
  field_simp [(hw x).ne']

theorem projected (f : Signal I) : Lower (project w f) := by
  rw [lower_iff]
  have hm := (positive hw).ne'
  have h : contrast (project w f) =
      contrast f - (contrast f / inverseMass w) * inverseMass w := by
    unfold contrast
    rw [show inverseMass w = ∑ x, 1 / w x from rfl]
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    simp only [project,dual,contrast,inverseMass]
    rw [mul_sub]
    congr 1
    rw [← mul_div_assoc,← mul_div_assoc,← mul_assoc,mul_right_comm,voice_sq]
    ring
  rw [h,div_mul_cancel₀ _ hm,sub_self]

theorem split_cost (f : Signal I) {g : Signal I} (hg : Lower g) :
    cost w f g = (contrast f)^2 / inverseMass w + cost w (project w f) g := by
  let c := contrast f / inverseMass w
  have per (x : I → Bool) :
      w x * (f x - g x)^2 =
      c^2 * (1/w x) + 2*c * (voice univ x * project w f x - voice univ x * g x)
        + w x * (project w f x - g x)^2 := by
    have hx := (hw x).ne'
    have hp : project w f x = f x - c * (voice univ x / w x) := rfl
    have hz : (voice univ x)^2 = 1 := by rw [sq,voice_sq]
    rw [hp]
    field_simp
    ring_nf
    rw [hz]
    ring
  have hq : cost w f g = c^2 * inverseMass w +
      2*c*(contrast (project w f) - contrast g) + cost w (project w f) g := by
    simp only [cost,inverseMass,contrast,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl (fun x _ => per x)
  have hm := (positive hw).ne'
  rw [hq,(lower_iff _).mp (projected hw f),(lower_iff _).mp hg]
  have hc : c^2 * inverseMass w = (contrast f)^2 / inverseMass w := by
    unfold c
    field_simp
  simp [hc]

theorem minimum (f : Signal I) {g : Signal I} (hg : Lower g) :
    (contrast f)^2 / inverseMass w ≤ cost w f g := by
  rw [split_cost hw f hg]
  exact le_add_of_nonneg_right
    (sum_nonneg (fun x _ => mul_nonneg (hw x).le (sq_nonneg _)))

theorem equality (f : Signal I) {g : Signal I} (hg : Lower g) :
    cost w f g = (contrast f)^2 / inverseMass w ↔ g = project w f := by
  rw [split_cost hw f hg,add_eq_left]
  constructor
  · intro h
    have hz := (sum_eq_zero_iff_of_nonneg
      (fun x _ => mul_nonneg (hw x).le (sq_nonneg (project w f x - g x)))).mp h
    funext x
    have z := (mul_eq_zero.mp (hz x (mem_univ _))).resolve_left (hw x).ne'
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp z)).symm
  · rintro rfl
    simp [cost]

end Budget

#print axioms age_test
#print axioms lower_iff
#print axioms missing_corner
#print axioms projected
#print axioms split_cost
#print axioms minimum
#print axioms equality

end Holonics.Prerequisites
