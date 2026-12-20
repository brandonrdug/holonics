import Mathlib.Tactic

/-!
# A boundary witnessed on both sides of a return

Fix an adjacent pair xx in the projected stream at each opportunity.
For a possible boundary b different from x, the stored triples count
how often b came just before the pair and how often it came just after.
The pairing of those observations may be unknown. Bound the number of
bxxb words for every pairing, including at censored ends of a passage.

Sum over x. A new boundary can be required to beat each rival even
after deleting every opportunity with any one centre. A weaker test
on the lower bounds alone is distinguished from this certificate.
-/

namespace Holonics.ReturnBoundary
open Finset

def least (n l r : ℕ) := l - (n-r)
def most (l r : ℕ) := min l r

theorem reverse (n l r : ℕ) (hl : l ≤ n) (hr : r ≤ n) :
    least n l r = least n r l ∧ most l r = most r l := by
  unfold least most
  omega

/-- Given two margins, all four cells of the table are nonnegative
precisely on this interval. Each value can occur in a count table. -/
theorem possible (n l r k : ℕ) (hl : l ≤ n) (hr : r ≤ n) :
    (∃ a b c : ℕ, k+a=l ∧ k+b=r ∧ k+a+b+c=n) ↔
    least n l r ≤ k ∧ k ≤ most l r := by
  unfold least most
  constructor
  · rintro ⟨a,b,c,ha,hb,hc⟩
    omega
  · intro h
    exact ⟨l-k,r-k,n-(k+(l-k)+(r-k)),by omega⟩

theorem counts {I : Type*} [DecidableEq I] {A B T : Finset I}
    (ha : A ⊆ T) (hb : B ⊆ T) :
    least T.card A.card B.card ≤ (A ∩ B).card ∧
      (A ∩ B).card ≤ most A.card B.card := by
  have meet := card_union_add_card_inter A B
  have ends := card_le_card (union_subset ha hb)
  have left := card_le_card (inter_subset_left (s₁:=A) (s₂:=B))
  have right := card_le_card (inter_subset_right (s₁:=A) (s₂:=B))
  have hl := card_le_card ha
  have hr := card_le_card hb
  unfold least most
  omega

section Centres
variable {X B : Type*} [Fintype X] [Fintype B] [DecidableEq X]

def total (p : B → X → ℕ) (b : B) := ∑ x, p b x
def remaining (p : B → X → ℕ) (b : B) (x : X) := ∑ i ∈ univ.erase x, p b i
def peak (p : B → X → ℕ) (b : B) := univ.sup (p b)

variable (low high p : B → X → ℕ)

omit [Fintype B] in
theorem within (lower : ∀ b x, low b x ≤ p b x) (upper : ∀ b x, p b x ≤ high b x)
    (b : B) (x : X) :
    total low b - peak low b ≤ remaining p b x ∧ remaining p b x ≤ total high b := by
  have a : low b x ≤ peak low b := le_sup (f:=low b) (mem_univ _)
  have le : remaining low b x ≤ remaining p b x := sum_le_sum (fun i _ => lower b i)
  have h : low b x + remaining low b x = total low b := add_sum_erase _ _ (mem_univ _)
  have k : p b x + remaining p b x = total p b := add_sum_erase _ _ (mem_univ _)
  have u : total p b ≤ total high b := sum_le_sum (fun i _ => upper b i)
  omega

omit [Fintype B] in
/-- Admission compares the weakest surviving lower bound with
every rival's upper bound, before the rival loses anything. -/
theorem admit_boundary (lower : ∀ b x, low b x ≤ p b x) (upper : ∀ b x, p b x ≤ high b x)
    (b : B) (cost : ℕ)
    (h : ∀ c, c ≠ b → total high c + cost < total low b - peak low b) :
    ∀ x c, c ≠ b → remaining p c x + cost < remaining p b x := by
  intro x c hc
  have first := (within low high p lower upper b x).1
  have second := (within low high p lower upper c x).2
  have enough := h c hc
  omega

/-- Keeping an already proposed boundary can compare guaranteed
returns alone. This conclusion concerns only those guaranteed counts. -/
theorem retain_boundary [DecidableEq B] (b : B) (cost : ℕ)
    (h : (∑ c, total low c) - total low b + cost < total low b - peak low b) :
    ∀ x, (∑ c ∈ univ.erase b, remaining low c x) + cost < remaining low b x := by
  intro x
  have each := within low low low (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  have le : (∑ c ∈ univ.erase b, remaining low c x) ≤ ∑ c ∈ univ.erase b, total low c :=
    sum_le_sum fun c _ => (each c x).2
  have all := add_sum_erase univ (total low) (mem_univ b)
  have own := (each b x).1
  omega

end Centres

#print axioms possible
#print axioms counts
#print axioms admit_boundary
#print axioms retain_boundary
end Holonics.ReturnBoundary
