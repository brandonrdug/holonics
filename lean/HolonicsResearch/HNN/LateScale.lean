import Mathlib.Tactic

/-!
# Acquiring a prerequisite after an observation

Separate the right to discard a margin from a mere occurrence of
one of its symbols. Then compare two clocks for a single consistent
reading of a fixed relation. The earlier observations can include
rows from the sitting in which the scale is first acquired.

These are sets of distinct stretches. We make no commutation claim
about the chronological retirement of a contradicted reading, a
change of code, or another reading competing for the same mark.
-/

namespace Holonics.LateScale

section Margin
variable {X : Type*}

/-- For a fixed nonempty edge, a witness is the entire remaining
string of digits, whichever side of the edge it stood on. -/
def beside (digits : Set X) (edge text : List X) (labels : Set (List X)) : Prop :=
  text ≠ [] ∧ (∀ x ∈ text, x ∈ digits) ∧
    (edge ++ text ∈ labels ∨ text ++ edge ∈ labels)

def witnessed (digits : Set X) (edge : List X) (labels : Set (List X)) : Prop :=
  ∃ a b, a ≠ b ∧ beside digits edge a labels ∧ beside digits edge b labels

/-- Repeating a spelling or moving it across the margin cannot
substitute for another numeral. -/
theorem deletion (D : Set X) (e : List X) (L : Set (List X)) :
    witnessed D e L ↔ ∀ lost, ∃ t, t ≠ lost ∧ beside D e t L := by
  constructor
  · rintro ⟨a,b,ne,ha,hb⟩ t
    by_cases same : a = t
    · subst t; exact ⟨b,ne.symm,hb⟩
    · exact ⟨a,same,ha⟩
  · intro h
    obtain ⟨a,_,ha⟩ := h []
    obtain ⟨b,ne,hb⟩ := h a
    exact ⟨b,a,ne,hb,ha⟩

/-- Once digits are fixed, an unrelated label without a witnessed
numeral cannot enlarge the set of margins. -/
theorem unrelated {D : Set X} {e : List X} {L N : Set (List X)}
    (apart : ∀ t, ¬beside D e t N) :
    witnessed D e (L ∪ N) ↔ witnessed D e L := by
  have h (t) : beside D e t (L ∪ N) ↔ beside D e t L := by
    have a := apart t
    simp only [beside,Set.mem_union] at a ⊢
    tauto
  simp only [witnessed,h]
end Margin

section Activation
open Finset
variable {I : Type*} [DecidableEq I]

/-- E precedes the new reading, N comes afterwards, R is the part
of E still in the hold. A and B are the earlier and later sets of
recognizable rows for this one candidate. -/
def active (E N R A B : Finset I) := E ∩ A ∪ N ∩ B ∪ R ∩ B
def missed (E N R A B : Finset I) := (E ∩ B) \ (A ∪ N ∪ R)

theorem once (E N R A B : Finset I) :
    active E N (R ∪ R) A B = active E N R A B := by rw [union_idempotent]

theorem unfound (E N R A B : Finset I) :
    ((E ∪ N) ∩ B) \ active E N R A B = missed E N R A B := by
  ext; simp only [active,missed,mem_inter,mem_union,mem_sdiff]; tauto

theorem loss {E N R A B : Finset I} (kept : R ⊆ E) (grows : A ⊆ B) :
    (missed E N R A B).card + (active E N R A B).card = ((E ∪ N) ∩ B).card := by
  rw [← unfound]
  apply card_sdiff_add_card_eq_card
  intro x hx
  simp only [active,mem_inter,mem_union] at hx ⊢
  rcases hx with (⟨e,a⟩|⟨n,b⟩)|⟨r,b⟩
  · exact ⟨.inl e,grows a⟩
  · exact ⟨.inr n,b⟩
  · exact ⟨.inl (kept r),b⟩

/-- The extra evidence consists precisely of retained rows newly
legible and still absent from later teaching. -/
theorem newRows {E N R A B : Finset I} (kept : R ⊆ E) :
    active E N R A B \ active E N ∅ A B = (R ∩ B) \ (A ∪ N) := by
  ext i
  have h : i ∈ R → i ∈ E := fun hi => kept hi
  simp only [active,mem_sdiff,mem_union,mem_inter,notMem_empty]
  tauto

def required (cost credit : ℕ) := cost/credit + 1

theorem threshold {credit : ℕ} (pos : 0 < credit) (cost n : ℕ) :
    cost < n*credit ↔ required cost credit ≤ n := (Nat.div_lt_iff_lt_mul pos).symm

/-- Number of losses compatible with still paying the name at
the time of activation. The strict comparison matters on ties. -/
theorem affordable {E N R A B : Finset I} (kept : R ⊆ E) (grows : A ⊆ B)
    {credit : ℕ} (pos : 0 < credit) (cost : ℕ) :
    cost < (active E N R A B).card * credit ↔
    (missed E N R A B).card + required cost credit ≤ ((E ∪ N) ∩ B).card := by
  rw [threshold pos,← loss (N := N) kept grows]
  omega

theorem borderline : required (38*65536) 428550 = 6 := by decide
end Activation

#print axioms deletion
#print axioms unrelated
#print axioms once
#print axioms newRows
#print axioms affordable
#print axioms borderline
end Holonics.LateScale
