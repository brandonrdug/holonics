import Mathlib.Tactic

/-!
# A matched comparison after withdrawing a conversation

Rows are fixed targets. Columns are possible sources of the part of
the context that changes. Charge a permutation against the intended
matching at identical exposures. Adding a difficulty to a target or a
general price to a source changes no complete comparison.

When one example leaves, give its predecessor its successor. Omitting
the two incident edges alone would retain an endpoint term. The change
of a closed comparison is exactly a four-cell contrast.
-/

namespace Holonics.ClosedComparison
open Finset Equiv
variable {I : Type*} [Fintype I]

def charge (C : I → I → ℤ) (p : Perm I) := ∑ i, (C i (p i) - C i i)

theorem invariant (C : I → I → ℤ) (p : Perm I) (u v : I → ℤ) :
    charge (fun i j => C i j + u i + v j) p = charge C p := by
  simp only [charge,sum_sub_distrib,sum_add_distrib,Equiv.sum_comp p v]
  ring

theorem cancels (u v : I → ℤ) (p : Perm I) : charge (fun i j => u i + v j) p = 0 := by
  simp [charge,sum_sub_distrib,Equiv.sum_comp p v]

variable [DecidableEq I]

def close (p : Perm I) (i : I) : Perm I := (swap i (p.symm i)).trans p

omit [Fintype I] in
theorem absent (p : Perm I) (i : I) : close p i i = i := by simp [close]

omit [Fintype I] in
theorem next (p : Perm I) (i : I) : close p i (p.symm i) = p i := by simp [close]

omit [Fintype I] in
theorem unchanged {p : Perm I} {i j : I} (a : j ≠ i) (b : j ≠ p.symm i) :
    close p i j = p j := by simp [close,swap_apply_of_ne_of_ne a b]

theorem surviving (C : I → I → ℤ) (p : Perm I) (i : I) :
    charge C (close p i) = ∑ j ∈ univ.erase i, (C j (close p i j) - C j j) := by
  rw [charge,← add_sum_erase _ _ (mem_univ i),absent,sub_self,zero_add]

theorem rectangle (C : I → I → ℤ) (p : Perm I) (i j : I) :
    charge C p - charge C ((swap i j).trans p) =
      C i (p i) + C j (p j) - C i (p j) - C j (p i) := by
  by_cases e : i = j
  · subst j
    simp [charge]
  have edge (k : I) :
      C k (p k) - C k k - (C k (((swap i j).trans p) k) - C k k) =
        (if k = i then C i (p i) - C i (p j) else 0) +
        (if k = j then C j (p j) - C j (p i) else 0) := by
    by_cases a : k = i
    · subst k; simp [e]
    by_cases b : k = j
    · subst k; simp [a]
    simp [a,b,swap_apply_of_ne_of_ne a b]
  rw [charge,charge,← sum_sub_distrib]
  simp_rw [edge]
  rw [sum_add_distrib]
  simp
  ring

/-- Only the one-step and two-step donor addresses are needed. -/
theorem withdrawal (C : I → I → ℤ) (p : Perm I) (i : I) :
    charge C p - charge C (close p i) =
      C i (p i) + C (p.symm i) i - C i i - C (p.symm i) (p i) := by
  simpa only [close,apply_symm_apply] using rectangle C p i (p.symm i)

theorem open_ends (u v : I → ℤ) (p : Perm I) (i : I) (h : p.symm i ≠ i) :
    (∑ j ∈ (univ.erase i).erase (p.symm i), (u j + v (p j) - (u j + v j))) =
      v (p.symm i) - v (p i) := by
  have h₀ := cancels u v p
  rw [charge,← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨h,mem_univ _⟩),apply_symm_apply] at h₀
  omega

omit [Fintype I] in
theorem route {i j a b : I} (h : i ≠ j) (k : a ≠ b) :
    ∃ p : Perm I, p i = a ∧ p j = b := by
  let q := swap i a
  have f : q i = a := swap_apply_left _ _
  have e : a ≠ q j := fun z => h (q.injective (f.trans z))
  exact ⟨q.trans (swap (q j) b),by simp [f,swap_apply_of_ne_of_ne e k],by simp⟩

/-- On a complete table, the only prices invisible under every
assignment are separate row and column prices. This requires access
to all permutations, not just two observed rotations. -/
theorem invisible [Nonempty I] (C : I → I → ℤ) :
    (∀ p, charge C p = 0) ↔ ∃ u v : I → ℤ, ∀ i j, C i j = u i + v j := by
  constructor
  · intro h
    obtain ⟨o⟩ := ‹Nonempty I›
    refine ⟨fun i => C i o - C o o,fun j => C o j,fun i j => ?_⟩
    by_cases hi : i = o
    · subst i; ring
    by_cases hj : j = o
    · subst j; ring
    obtain ⟨p,e,f⟩ := route hi hj
    have law := rectangle C p i o
    rw [h,h,e,f] at law
    change C i j = C i o - C o o + C o j
    omega
  · rintro ⟨u,v,m⟩ p
    rw [show C = fun i j => u i + v j from funext fun i => funext (m i)]
    exact cancels u v p

#print axioms invariant
#print axioms surviving
#print axioms withdrawal
#print axioms open_ends
#print axioms invisible
end Holonics.ClosedComparison
