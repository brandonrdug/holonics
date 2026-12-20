import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The two directions in which a remaining label can reach

Fix the first turn. A choice at each place now contributes one reduced
column, zero at the turn. Center every place on its first available
column. On each coordinate of the residue the remaining choices move
either forward or back. Their enclosing arcs add even across zero.

The first bound forgets a direction once it has covered the whole ring.
For the finer stride test the implementation retains both winding counts.
A positive test can be ambiguous. A negative test excludes all completions
at once.
-/

namespace Holonics.LabelReach

section Changes
variable {V : Type*} [AddCommGroup V]

/-- The centered problem has exactly the same solutions for any sequence
of reference columns. The original equations can check a leaf directly. -/
theorem center (x : V) (l : List (V × V)) :
    x - (l.map Prod.snd).sum = (l.map (fun e => e.1 - e.2)).sum ↔
      x = (l.map Prod.fst).sum := by
  have h : (l.map (fun e => e.1 - e.2)).sum =
      (l.map Prod.fst).sum - (l.map Prod.snd).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      abel
  rw [h, sub_left_inj]

end Changes

section Joint

open Finset
variable {I K : Type*} [Fintype I] [LinearOrder I] [Field K]

/-- Read the pivot columns of the reconstructed vector. Each basis
row has a leading one, with nothing in earlier columns. -/
def rebuild (rows : I → I → K) (c : I → K) (j : I) : K := ∑ i, c i * rows i j

/-- The first differing coefficient is visible in its own column.
The same argument works if more nonpivot columns have been omitted. -/
theorem faithful (rows : I → I → K) (monic : ∀ i, rows i i = 1)
    (later : ∀ i j, j < i → rows i j = 0) : Function.Injective (rebuild rows) := by
  classical
  intro u v e
  by_contra h
  let s := univ.filter (fun i => u i ≠ v i)
  have occupied : s.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let j := s.min' occupied
  have diff : u j ≠ v j := (mem_filter.mp (min'_mem s occupied)).2
  have z : ∑ i, (u i - v i) * rows i j = 0 := by
    simp only [sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun e j)
  rw [sum_eq_single j] at z
  · rw [monic, mul_one] at z
    exact diff (sub_eq_zero.mp z)
  · intro i _ ne
    rcases lt_or_gt_of_ne ne with before | after
    · have he : u i = v i := by
        by_contra hd
        exact before.not_ge (min'_le s i (mem_filter.mpr ⟨mem_univ _,hd⟩))
      rw [he, sub_self, zero_mul]
    · rw [later i j after, mul_zero]
  · simp

variable {C V : Type*} [AddCommGroup C] [AddCommGroup V]

/-- Any feasible suffix must reconstruct its entire residual. Agreement
on individually projected intervals is insufficient. -/
theorem possible_only_in_range (f : C →+ V) (x : V) (choices : List C)
    (ok : x = (choices.map f).sum) : x ∈ Set.range f := by
  exact ⟨choices.sum, (map_list_sum f choices).trans ok.symm⟩

theorem coordinates_iff (f : C →+ V) (one : Function.Injective f)
    (x : C) (choices : List C) : f x = (choices.map f).sum ↔ x = choices.sum := by
  rw [← map_list_sum, one.eq_iff]

end Joint

structure Arc where
  fore : ℕ
  back : ℕ
deriving DecidableEq

def covers (m : ℕ) (a : Arc) (x : ℕ) : Prop :=
  x < m ∧ (x ≤ a.fore ∨ m-x ≤ a.back)

def join (m : ℕ) (a b : Arc) : Arc :=
  ⟨min (m-1) (a.fore + b.fore), min (m-1) (a.back + b.back)⟩

def short (m x : ℕ) : Arc := if x ≤ m/2 then ⟨x,0⟩ else ⟨0,m-x⟩

theorem lift {m x : ℕ} (h : x < m) : covers m (short m x) x := by
  unfold covers short
  split <;> simp [h]

theorem step {m x y : ℕ} {a b : Arc} (hx : covers m a x) (hy : covers m b y) :
    covers m (join m a b) ((x+y)%m) := by
  unfold covers join at *
  dsimp only
  by_cases h : x+y < m
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ x+y), Nat.mod_eq_of_lt (by omega : x+y-m < m)]
    omega

def suffix (m : ℕ) : List Arc → Arc
  | [] => ⟨0,0⟩
  | a :: t => join m a (suffix m t)

/-- Even choices correlated across places are covered. No independence
and no coprimality of the place radices is needed. -/
theorem safe {m : ℕ} (hm : 0 < m) {as : List Arc} {xs : List ℕ}
    (h : List.Forall₂ (covers m) as xs) : covers m (suffix m as) (xs.sum % m) := by
  induction h with
  | nil => simp [suffix,covers,hm]
  | cons h _ ih =>
    rw [List.sum_cons, suffix, Nat.add_mod, Nat.mod_eq_of_lt h.1]
    exact step h ih

theorem prune {m x : ℕ} (hm : 0 < m) (as : List Arc) (outside : ¬covers m (suffix m as) x)
    (xs : List ℕ) (h : List.Forall₂ (covers m) as xs) : xs.sum % m ≠ x := by
  rintro rfl
  exact outside (safe hm h)

/-- A smallest hole. This is why a successful bound still needs an
equation check at the end. -/
theorem hole : covers 5 ⟨2,0⟩ 1 ∧ 1 ∉ ([0,2] : List ℕ) := by
  simp [covers]

section Lifts

/-- A stride constraint survives addition, independently of which
direction is used to represent each change. -/
theorem add_stride {s t x y : ℕ} (hx : s ∣ x) (hy : t ∣ y) :
    Nat.gcd s t ∣ x + y :=
  Nat.dvd_add (dvd_trans (Nat.gcd_dvd_left _ _) hx) (dvd_trans (Nat.gcd_dvd_right _ _) hy)

def hits (d s r fore back : ℕ) : Prop :=
  (∃ x ≤ fore, x ≡ r [MOD d] ∧ s ∣ x) ∨
  (∃ y ≤ back, d ∣ y+r ∧ s ∣ y)

/-- The two actual sums of the chosen lifts are bounded by the sums of
the directional maxima. Cancelling what met leaves one of the two
admissible witnesses, even if both sums include full turns. -/
theorem hit_of_lifts {d s r f b x y : ℕ}
    (hx : x ≤ f) (hy : y ≤ b) (sx : s ∣ x) (sy : s ∣ y) (hr : x ≡ y+r [MOD d]) :
    hits d s r f b := by
  by_cases h : y ≤ x
  · refine .inl ⟨x-y,by omega,?_,Nat.dvd_sub sx sy⟩
    apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl (n := d) y)
    rwa [Nat.add_sub_of_le h]
  · refine .inr ⟨y-x,by omega,Nat.modEq_zero_iff_dvd.mp ?_,Nat.dvd_sub sy sx⟩
    apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl (n := d) x)
    rw [← add_assoc, Nat.add_sub_of_le (by omega : x ≤ y), add_zero]
    exact hr.symm

theorem compatible {d s r f b : ℕ} (h : hits d s r f b) : Nat.gcd d s ∣ r := by
  have hd := Nat.gcd_dvd_left d s
  have hs := Nat.gcd_dvd_right d s
  rcases h with ⟨x,_,hx,hx'⟩ | ⟨y,_,hy,hy'⟩
  · exact Nat.modEq_zero_iff_dvd.mp ((hx.symm.of_dvd hd).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_trans hs hx')))
  · exact (Nat.dvd_add_iff_right (dvd_trans hs hy')).mpr (dvd_trans hd hy)

/-- Even for non-coprime clocks it suffices to check the two nearest
lifts. The least forward lift is z. The least backward magnitude is its
complement in one joint period. This statement is for nonzero phases. -/
theorem nearest {d s r z : ℕ} (hz : z ≡ r [MOD d]) (hs : s ∣ z)
    (hp : 0 < z) (hlt : z < Nat.lcm d s) (f b : ℕ) :
    hits d s r f b ↔ z ≤ f ∨ Nat.lcm d s - z ≤ b := by
  have reverse (y : ℕ) : d ∣ y+z ↔ d ∣ y+r := by
    rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
    exact (Nat.ModEq.add_left y hz).congr_left
  constructor
  · rintro (⟨x, hx, hr, hx'⟩ | ⟨y, hy, hr, hy'⟩)
    · have hm := Nat.mod_lcm (hr.trans hz.symm)
        ((Nat.modEq_zero_iff_dvd.mpr hx').trans (Nat.modEq_zero_iff_dvd.mpr hs).symm)
      unfold Nat.ModEq at hm
      rw [Nat.mod_eq_of_lt hlt] at hm
      exact Or.inl (hm ▸ (Nat.mod_le x (Nat.lcm d s)).trans hx : z ≤ f)
    · have hdiv := Nat.lcm_dvd ((reverse y).mpr hr) (Nat.dvd_add hy' hs)
      have := Nat.le_of_dvd (by omega : 0 < y+z) hdiv
      exact .inr (by omega)
  · rintro (h | h)
    · exact .inl ⟨z,h,hz,hs⟩
    · refine .inr ⟨_,h,(reverse _).mp ?_,?_⟩
      · rw [Nat.sub_add_cancel hlt.le]
        exact Nat.dvd_lcm_left _ _
      · exact Nat.dvd_sub (Nat.dvd_lcm_right _ _) hs

/-- Divide out the common factor first. In the resulting coprime chart
the lifted phases are ordinary CRT data. -/
theorem joined {d s g r : ℕ} (co : Nat.Coprime d s) (hg : 0 < g)
    (hd : d ≠ 0) (hs : s ≠ 0) (hr : 0 < r) (h : r < d) (f b : ℕ) :
    let z : ℕ := g * (Nat.chineseRemainder co r 0).val
    hits (g*d) (g*s) (g*r) f b ↔ z ≤ f ∨ g*(d*s)-z ≤ b := by
  let u := Nat.chineseRemainder co r 0
  have hu : u.val ≡ r [MOD d] := u.property.1
  have hl : u.val < d*s := Nat.chineseRemainder_lt_mul co _ _ hd hs
  have hn : 0 < u.val := by
    have eq : u.val % d = r := Eq.trans hu (Nat.mod_eq_of_lt h)
    exact lt_of_lt_of_le (hr.trans_eq eq.symm) (Nat.mod_le _ _)
  have period : Nat.lcm (g*d) (g*s) = g*(d*s) := by
    rw [Nat.lcm_mul_left, co.lcm_eq_mul]
  dsimp only
  rw [← period]
  exact nearest (hu.mul_left' g) (Nat.mul_dvd_mul_left g (Nat.modEq_zero_iff_dvd.mp u.property.2))
    (Nat.mul_pos hg hn) (period.symm ▸ Nat.mul_lt_mul_of_pos_left hl hg) f b

theorem opposite {d s r q : ℕ} (hr : r ≤ d) (hq : q < s) :
    d*s - (r + d*q) = (d-r) + d*(s-1-q) := by
  apply Nat.sub_eq_of_eq_add
  have hw : s = (s-1-q)+q+1 := by omega
  calc
    d*s = d*((s-1-q)+q+1) := congrArg (d * ·) hw
    _ = (d-r+r) + d*(s-1-q) + d*q := by rw [Nat.sub_add_cancel hr]; ring
    _ = _ := by omega

end Lifts

#print axioms center
#print axioms faithful
#print axioms coordinates_iff
#print axioms prune
#print axioms nearest
#print axioms joined

end Holonics.LabelReach
