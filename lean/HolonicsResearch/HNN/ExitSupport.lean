import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic

/-!
# Which coordinates can an answer reach?

Rows act in the order in which a reading eliminates its pivots. An
answer can supply columns from a set A. A row can introduce its own
nonzero coordinates only after its pivot is in reach. This gives a
forward pass over supports, independent of all proposed spellings.

A nonzero coordinate of the reduced history outside the resulting set
rules out the whole family of answers. Cancellation inside the set can
still prevent any particular answer. The exclusion direction needs
neither a division nor a choice of basis.
-/

namespace Holonics.ExitSupport

variable {I R : Type*} [Ring R]

structure Row (I R : Type*) where
  pivot : I
  entries : I → R

def take (r : Row I R) (x : I → R) : I → R :=
  fun j => x j - x r.pivot * r.entries j

def advance (r : Row I R) (A : Set I) : Set I :=
  A ∪ {j | r.pivot ∈ A ∧ r.entries j ≠ 0}

def normal (rows : List (Row I R)) (x : I → R) : I → R :=
  rows.foldl (fun y r => take r y) x

def reach (rows : List (Row I R)) (A : Set I) : Set I :=
  rows.foldl (fun B r => advance r B) A

theorem linear_add (rows : List (Row I R)) (x y : I → R) :
    normal rows (x + y) = normal rows x + normal rows y := by
  induction rows generalizing x y with
  | nil => rfl
  | cons r rows ih =>
    change normal rows (take r (x+y)) = normal rows (take r x) + normal rows (take r y)
    rw [← ih]
    congr 1
    ext j
    simp only [take, Pi.add_apply, add_mul]
    abel

theorem support (rows : List (Row I R)) {A : Set I} {x : I → R}
    (h : ∀ j, x j ≠ 0 → j ∈ A) :
    ∀ j, normal rows x j ≠ 0 → j ∈ reach rows A := by
  induction rows generalizing A x with
  | nil => exact h
  | cons r rows ih =>
    apply ih (A := advance r A) (x := take r x)
    intro j hj
    by_cases h₀ : x j = 0
    · right
      constructor
      · apply h r.pivot
        intro hp
        exact hj (by simp [take, hp, h₀])
      · intro he
        exact hj (by simp [take, he, h₀])
    · exact Or.inl (h j h₀)

theorem outside (rows : List (Row I R)) {A : Set I} {answer : I → R}
    (h : ∀ j, answer j ≠ 0 → j ∈ A) {i : I} (hi : i ∉ reach rows A)
    (history : I → R) :
    normal rows (history + answer) i = normal rows history i := by
  have hx : normal rows answer i = 0 := by
    by_contra he
    exact hi (support rows h i he)
  rw [linear_add, Pi.add_apply, hx, add_zero]

theorem no_completion (rows : List (Row I R)) {A : Set I} {i : I} (hi : i ∉ reach rows A)
    {history : I → R} (hh : normal rows history i ≠ 0)
    (answer : I → R) (h : ∀ j, answer j ≠ 0 → j ∈ A) :
    normal rows (history + answer) ≠ 0 := by
  intro hzero
  apply hh
  rw [← outside rows h hi history, hzero]
  rfl

/-- A second pass through the rows fixes a residual which is zero
at each pivot. The exclusion test can look at that residual directly. -/
theorem fixed (rows : List (Row I R)) {x : I → R}
    (h : ∀ r ∈ rows, x r.pivot = 0) : normal rows x = x := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    have hx : take r x = x := by
      ext j
      simp [take, h r (by simp)]
    change normal rows (take r x) = x
    rw [hx]
    exact ih (fun s hs => h s (List.mem_cons_of_mem r hs))

theorem reject_residual (rows : List (Row I R)) {A : Set I} {i : I}
    (hi : i ∉ reach rows A) {x : I → R} (pivot : ∀ r ∈ rows, x r.pivot = 0)
    (hx : x i ≠ 0) (answer : I → R) (h : ∀ j, answer j ≠ 0 → j ∈ A) :
    normal rows (x + answer) ≠ 0 :=
  no_completion rows hi (history := x) (by rw [fixed rows pivot]; exact hx) answer h

/-- A unit pivot and no later contribution at that pivot are all
the triangularity required here. -/
def echelon : List (Row I R) → Prop
  | [] => True
  | r :: rest => r.entries r.pivot = 1 ∧
      (∀ q ∈ rest, q.entries r.pivot = 0) ∧ echelon rest

theorem preserved (rows : List (Row I R)) (x : I → R) (i : I)
    (h : ∀ r ∈ rows, r.entries i = 0) : normal rows x i = x i := by
  induction rows generalizing x with
  | nil => rfl
  | cons r rows ih =>
    change normal rows (take r x) i = x i
    rw [ih _ (fun q hq => h q (List.mem_cons_of_mem r hq))]
    simp [take, h r (by simp)]

theorem pivots_zero (rows : List (Row I R)) (h : echelon rows) (x : I → R) :
    ∀ r ∈ rows, normal rows x r.pivot = 0 := by
  induction rows generalizing x with
  | nil => simp
  | cons r rows ih =>
    obtain ⟨one, later, tail⟩ := h
    intro q hq
    rcases List.mem_cons.mp hq with first | inside
    · subst q
      change normal rows (take r x) r.pivot = 0
      rw [preserved _ _ _ later]
      simp [take, one]
    · exact ih tail (take r x) q inside

theorem idempotent (rows : List (Row I R)) (h : echelon rows) (x : I → R) :
    normal rows (normal rows x) = normal rows x :=
  fixed rows (pivots_zero rows h x)

end Holonics.ExitSupport
