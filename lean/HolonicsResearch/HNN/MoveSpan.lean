import Mathlib

/-!
# HNN.MoveSpan: a move is fixed on the span of the rows it moved

[definition] A symbol enters a place as its row and a face that is tied reads a class through that same row
(`z(a) = ⟨E(a), R r̂(x) + b_R⟩ + c_a`), so a transport that carries a row whole writes whatever symbol the row is. A move is the
linear part of that transport from the place it hears to the place it writes. A deposit compares the move on the rows of the symbols
its records are made of, and on nothing else.

[proved-derived; formal-checked] What is proved (November 30).

1. **Fixed on the span** (`fixed_on_span`): two moves that agree on a set of rows agree on every row inside the set's span. A
   comparison on the rows of ten symbols fixes the move on their span and says nothing of a row outside it.
2. **Carried whole inside the span** (`carries_span`): a move that carries each moved row whole carries every row of their span whole.
3. **A row splits** (`write_splits`): for a row with a part inside the span and a part outside, the move writes the inside part whole
   and does to the outside part whatever it does there. A symbol the move never moved is reached by the part of its row inside the
   span of the rows the move did move.
4. **A word on shared rows is carried** (`carries_word`): a symbol held as a word, a sum of one shared row a ring, is carried whole by
   a move that carries the rings' rows whole. A move fixed on symbols whose words span the rings' rows is fixed on every symbol.

The count beside item 4, not proved here: rings of periods `p₁ … p_k`, one row a residue, hold `∏ pᵢ` symbols on `Σ pᵢ` rows whose
words span `Σ pᵢ − (k − 1)` dimensions (each word takes one row of every ring, so the rings' sums agree).

Read on the machine the same day (`tools/row_span.py` on the line's state): a letter's row lies 0.11 inside the span of the ten
digits' rows, and her copies of letters hold 3 of 79 items where her copies of digits are written whole. Record:
`research/records/2026-11-30_A_MOVE_IS_FIXED_ON_THE_SPAN_OF_THE_ROWS_IT_MOVED_A_KIND_IS_CALLED_BY_THE_SYMBOLS_ITS_RECORDS_ARE_MADE_OF_AND_A_DRAWN_COUNT_OF_RECORDS_CARRIES_A_RECORDS_ADDRESS_TO_EVERY_DEPTH.md`.
-/

namespace Holonics.HNN.MoveSpan

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]

/-- Two moves that agree on a set of rows agree on every row inside its span. -/
theorem fixed_on_span {f g : M →ₗ[R] N} {s : Set M} (h : Set.EqOn f g s) {x : M} (hx : x ∈ Submodule.span R s) :
    f x = g x :=
  LinearMap.eqOn_span h hx

/-- A move that carries each moved row whole carries every row of their span whole. -/
theorem carries_span {f : M →ₗ[R] M} {s : Set M} (h : ∀ x ∈ s, f x = x) {x : M} (hx : x ∈ Submodule.span R s) :
    f x = x := by
  have key : Set.EqOn f (LinearMap.id : M →ₗ[R] M) s := fun y hy => by simpa using h y hy
  simpa using fixed_on_span key hx

/-- A row with a part inside the span and a part outside: the inside part is written whole, the outside part as the move does there. -/
theorem write_splits {f : M →ₗ[R] M} {s : Set M} (h : ∀ x ∈ s, f x = x) {p : M} (hp : p ∈ Submodule.span R s) (q : M) :
    f (p + q) = p + f q := by
  rw [map_add, carries_span h hp]

/-- A symbol held as a word, a sum of shared rows, is carried whole by a move that carries the shared rows whole. -/
theorem carries_word {ι : Type*} {f : M →ₗ[R] M} {rows : Set M} (h : ∀ x ∈ rows, f x = x) (t : Finset ι) (w : ι → M)
    (hw : ∀ i ∈ t, w i ∈ rows) : f (∑ i ∈ t, w i) = ∑ i ∈ t, w i :=
  carries_span h (Submodule.sum_mem _ fun i hi => Submodule.subset_span (hw i hi))

end Holonics.HNN.MoveSpan
