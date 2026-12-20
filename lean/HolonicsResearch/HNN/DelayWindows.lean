import Mathlib.Tactic

/-!
# Keeping the order of cues across two passages

A cue at position p, with d later units in the question, marks the
L possible positions beginning at p+1+d in an earlier passage. The
delay is measured in units, before projecting a unit to its letters.
We compare assignments of the same delays to the same occurrences.
-/

namespace Holonics.DelayWindows
open Finset

def window (L p d : ℕ) := Ico (p+1+d) (p+1+d+L)

def gap (a b : ℕ) := (a-b)+(b-a)

theorem pair (L p d q e : ℕ) :
    ((window L p d) ∩ (window L q e)).card = L - gap (p+d) (q+e) := by
  have items : window L p d ∩ window L q e =
      Ico (max (p+1+d) (q+1+e)) (min (p+1+d+L) (q+1+e+L)) := by
    ext i
    simp only [window,mem_inter,mem_Ico]
    omega
  rw [items,Nat.card_Ico,gap]
  omega

/-- The order-sensitive part of the triangular overlap. Here H is
the separation in history, Q the separation in the question. -/
theorem oriented (L p d H Q : ℕ) :
    ((window L p (d+Q)) ∩ (window L (p+H) d)).card =
      ((window L p d) ∩ (window L (p+H) (d+Q))).card +
        min (2*min H Q) (L - gap H Q) := by
  rw [pair,pair]
  unfold gap
  omega

section Order
variable {I : Type*} [Fintype I] [LinearOrder I]

theorem across (e : Equiv.Perm I) (i : I) : ∃ j ≤ i, i ≤ e j := by
  by_contra! h
  let A := univ.filter (fun j => j ≤ i)
  have sub : A.map e.toEmbedding ⊆ A.erase i := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
    have lt := h j (mem_filter.mp hj).2
    exact mem_erase.mpr ⟨lt.ne,mem_filter.mpr ⟨mem_univ _,lt.le⟩⟩
  have bound := card_le_card sub
  rw [card_map,card_erase_of_mem (by simp [A])] at bound
  have pos : 0 < A.card := card_pos.mpr ⟨i,by simp [A]⟩
  omega

/-- History advances and the age of a query cue decreases. Every
common position surviving a permutation of the ages also survives
this pairing. Clipping both by the same boundary preserves inclusion. -/
theorem order {p d : I → ℕ} (hp : Monotone p) (hd : Antitone d)
    (L : ℕ) (e : Equiv.Perm I) (t : ℕ)
    (ok : ∀ i, t ∈ window L (p i) (d (e i))) :
    ∀ i, t ∈ window L (p i) (d i) := by
  intro i
  obtain ⟨a,ha,ea⟩ := across e i
  obtain ⟨b,hb,eb⟩ : ∃ b ≥ i, e b ≤ i := across (I:=OrderDual I) e i
  have high := (mem_Ico.mp (ok a)).2
  have low := (mem_Ico.mp (ok b)).1
  apply mem_Ico.mpr
  have left := hp ha
  have right := hp hb
  have later := hd ea
  have earlier := hd eb
  omega

theorem retained {p d : I → ℕ} (hp : Monotone p) (hd : Antitone d)
    (L : ℕ) (e : Equiv.Perm I) (allowed : Finset ℕ) :
    (allowed.filter fun t => ∀ i, t ∈ window L (p i) (d (e i))) ⊆
    (allowed.filter fun t => ∀ i, t ∈ window L (p i) (d i)) := by
  intro t ht
  obtain ⟨inT,h⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨inT,order hp hd L e t h⟩

end Order

section Scores
variable {I : Type*} [Fintype I]

/-- All occurrences of a cue contribute their union, with a single
price on every marked position. -/
def marks (L d : ℕ) (sites : Finset ℕ) := sites.biUnion fun p => window L p d

theorem marked {L d t : ℕ} {sites : Finset ℕ} :
    t ∈ marks L d sites ↔ ∃ p ∈ sites, p+1+d ≤ t ∧ t < p+1+d+L := by
  simp [marks,window]

def score (M : I → Finset ℕ) (w : I → ℕ) (t : ℕ) : ℕ :=
  ∑ i, if t ∈ M i then w i else 0

/-- Ordered pairs, including the diagonal. Distinct cue names can
share occurrences, so the individual masses need not add in energy. -/
theorem joint (M : I → Finset ℕ) (w : I → ℕ) (T : Finset ℕ) :
    (∑ t ∈ T, score M w t ^ 2) =
      ∑ i, ∑ j, w i * w j * (T ∩ M i ∩ M j).card := by
  let f (i : I) (t : ℕ) := if t ∈ M i then w i else 0
  have expand (t : ℕ) : score M w t ^ 2 = ∑ i, ∑ j, f i t * f j t := by
    simp only [score,f,sq,sum_mul,mul_sum]
    rw [sum_comm]
  simp_rw [expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have e : (T ∩ M i ∩ M j) = T.filter (fun t => t ∈ M i ∧ t ∈ M j) := by
    ext
    simp
  rw [e,mul_comm (w i * w j),← smul_eq_mul,← sum_const,sum_filter]
  apply sum_congr rfl
  intro t _
  by_cases hi : t ∈ M i <;> simp [f,hi]

end Scores

#print axioms oriented
#print axioms retained
#print axioms joint
end Holonics.DelayWindows
