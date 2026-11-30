import Mathlib

/-!
# HNN.NearestRecord: the comparisons a region poses do not fix an address past the count of units they pose

[definition] A region is a chain of records, each closed by a line feed. A compared place hears the line feeds behind it in its
region, a list `feeds` in their order. An address of a record's far item runs through one of them: `nearest` through the last line
feed behind the place (the open record's own start), `first` through the region's first.

[proved-derived; formal-checked] What is proved (November 30).

1. **Alike under two** (`first_eq_nearest_of_length_le_one`): where at most one line feed stands behind a place, the two addresses
   are one. A line whose regions hold two records poses no other place.
2. **Apart from two on** (`first_ne_nearest_of_two`): where two or more distinct line feeds stand behind, the two addresses differ.
3. **The posed count does not fix the address** (`posed_count_does_not_fix_the_address`): there are two addresses that every region
   of at most one line feed behind reads alike and every deeper region reads apart. A comparison that never poses the deeper place
   holds both in one class, and a probe that poses it parts them: retention is the quotient sufficient for the admitted future, and
   the admitted future of a line of two records a region does not admit the fourth record.
4. **The drawn count** (`drawn_total`, `drawn_mean`, `drawn_deep`): a count drawn on the octaves `[1, 2)`, `[2, 4)`, `[4, 8)`, a
   third of the regions an octave and the counts of an octave alike, holds three records a region on the mean, and four of every
   nine records stand with two or more line feeds behind them.

The instance (the record of November 30): the terrain panel of November 21 set a held record fourth in its region; the line's
regions held two records from that evening on; at one state the panel wrote 53 of 96 held records whole where the same writer
wrote 89 with one record before and 91 with none, and 8 of its 11 missed copies and reversals wrote an earlier record's item at
the same place of its record.
-/

namespace Holonics.HNN.NearestRecord

open Finset

variable {α : Type*}

/-- [definition] The address through the line feed nearest behind a place: the open record's own start. -/
def nearest (feeds : List α) : Option α := feeds.getLast?

/-- [definition] The address through the first line feed of the region. -/
def first (feeds : List α) : Option α := feeds.head?

/-- [proved-derived; formal-checked] **Alike under two**: with at most one line feed behind a place the two addresses are one. -/
theorem first_eq_nearest_of_length_le_one (feeds : List α) (h : feeds.length ≤ 1) : first feeds = nearest feeds := by
  match feeds, h with
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: _, h => simp at h

/-- [proved-derived; formal-checked] **Apart from two on**: with two or more distinct line feeds behind a place the two addresses
differ. -/
theorem first_ne_nearest_of_two (feeds : List α) (hn : feeds.Nodup) (h : 2 ≤ feeds.length) : first feeds ≠ nearest feeds := by
  match feeds, hn, h with
  | [], _, h => simp at h
  | [_], _, h => simp at h
  | a :: b :: t, hn, _ =>
    intro e
    have hlast : (b :: t).getLast? = some a := by
      have e' : some a = (a :: b :: t).getLast? := e
      rw [List.getLast?_cons_cons] at e'
      exact e'.symm
    exact (List.nodup_cons.mp hn).1 (List.mem_of_getLast? hlast)

/-- [proved-derived; formal-checked] **The posed count does not fix the address**: two addresses that every place with at most one
line feed behind reads alike and every place with two or more distinct ones reads apart. -/
theorem posed_count_does_not_fix_the_address :
    ∃ f g : List ℕ → Option ℕ, (∀ L, L.length ≤ 1 → f L = g L) ∧ ∀ L, L.Nodup → 2 ≤ L.length → f L ≠ g L :=
  ⟨first, nearest, first_eq_nearest_of_length_le_one, first_ne_nearest_of_two⟩

/-- [definition] The share of regions that hold `n` records where the count is drawn on the octaves under eight: a third an octave,
the counts of an octave alike. -/
def share : ℕ → ℚ
  | 1 => 1 / 3
  | 2 => 1 / 6
  | 3 => 1 / 6
  | 4 => 1 / 12
  | 5 => 1 / 12
  | 6 => 1 / 12
  | 7 => 1 / 12
  | _ => 0

/-- [proved-derived; formal-checked] The shares are one draw. -/
theorem drawn_total : ∑ n ∈ range 8, share n = 1 := by
  simp only [sum_range_succ, sum_range_zero, share]
  norm_num

/-- [proved-derived; formal-checked] **Three records a region on the mean.** -/
theorem drawn_mean : ∑ n ∈ range 8, share n * n = 3 := by
  simp only [sum_range_succ, sum_range_zero, share]
  norm_num

/-- [proved-derived; formal-checked] **The deep records**: a region of `n` records holds `n − 2` with two or more line feeds behind
them, four thirds a region on the mean, so four of every nine records. -/
theorem drawn_deep : ∑ n ∈ range 8, share n * ((n - 2 : ℕ) : ℚ) = 4 / 3 ∧ (4 / 3 : ℚ) / 3 = 4 / 9 := by
  constructor
  · simp only [sum_range_succ, sum_range_zero, share]
    norm_num
  · norm_num

end Holonics.HNN.NearestRecord
