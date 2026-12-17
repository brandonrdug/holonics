import Holonics.Geometry.PhaseCarry

/-!
# A finite budget crossing a succession of cuts

An upper port has budget `B`. Its lower ports present weights adding to
`D`. Emit the winding of `r + B*x` at each lower port and hand the phase
to the next. The law concerns a receiver's own weights. A different
receiver can use a different denominator and a different clock.

The reflection is on the *cells* of the phase circle, hence `D-1-r`.
This matters at a tie. Reversing an edge alone will in general give
a different quotient. Reversing it with the conjugate phase recovers
the same quotient, including on a boundary.
-/

namespace Holonics.Apportion

open Geometry.PhaseCarry

def pay (B D r x : ℕ) : ℕ := winding D (r + B*x)
def next (B D r x : ℕ) : ℕ := phase D (r + B*x)
def mirror (D r : ℕ) : ℕ := D - 1 - r

theorem account (B D r x : ℕ) :
    next B D r x + D * pay B D r x = r + B*x :=
  phase_add_winding D _

theorem next_lt {D : ℕ} (h : 0 < D) (B r x : ℕ) : next B D r x < D :=
  Nat.mod_lt _ h

theorem merge (B r x y : ℕ) {D : ℕ} (h : 0 < D) :
    pay B D r (x+y) = pay B D r x + pay B D (next B D r x) y ∧
    next B D r (x+y) = next B D (next B D r x) y := by
  unfold pay next
  rw [Nat.mul_add, ← add_assoc, winding_add_right _ _ _ h]
  exact ⟨rfl, (Nat.mod_add_mod _ _ _).symm⟩

/-- Reaching the full declared weight is a cycle of the lower clock. -/
theorem closed (B : ℕ) {D r : ℕ} (hr : r < D) :
    pay B D r D = B ∧ next B D r D = r := by
  have hd : 0 < D := by omega
  simp [pay, next, phase, winding, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hr,
    Nat.mod_eq_of_lt hr]

theorem reflect (B x : ℕ) {D r : ℕ} (hr : r < D) :
    let s := next B D r x
    pay B D (mirror D s) x = pay B D r x ∧ next B D (mirror D s) x = mirror D r := by
  have hd : 0 < D := by omega
  have hs := next_lt hd B r x
  have e := account B D r x
  have h : mirror D (next B D r x) + B*x = mirror D r + D * pay B D r x := by
    unfold mirror
    omega
  have hm : mirror D r < D := by unfold mirror; omega
  dsimp only
  change (mirror D (next B D r x) + B*x) / D = _ ∧
    (mirror D (next B D r x) + B*x) % D = _
  rw [h, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hm, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hm, zero_add]
  exact ⟨rfl, rfl⟩

/-- The same exposure repeated at the next finer radix. The omitted
phase would be the entire second observation when the first pays zero. -/
theorem refine (B r x radix : ℕ) {D : ℕ} (h : 0 < D) :
    pay (radix*B) D (radix*r) x =
      radix * pay B D r x + (radix * next B D r x) / D := by
  have hmul : radix*r + radix*B*x =
      radix*next B D r x + D*(radix*pay B D r x) := by
    calc
      _ = radix * (r + B*x) := by ring
      _ = _ := by rw [← account B D r x]; ring
  change (radix*r + radix*B*x)/D = _
  rw [hmul, Nat.add_mul_div_left _ _ h, add_comm]


/-- The quotas in the order of the crossings. -/
def itinerary (B D r : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => pay B D r x :: itinerary B D (next B D r x) xs

theorem rest (B : ℕ) {D r : ℕ} (hr : r < D) :
    pay B D r 0 = 0 ∧ next B D r 0 = r := by
  simp [pay, next, phase, winding, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]

/-- A receiver that merges any adjacent run sees its total investment,
even if the pieces would each pay nothing in isolation. -/
theorem itinerary_sum (B : ℕ) {D r : ℕ} (hr : r < D) (xs : List ℕ) :
    (itinerary B D r xs).sum = pay B D r xs.sum := by
  induction xs generalizing r with
  | nil => simp [itinerary, (rest B hr).1]
  | cons x xs ih =>
    have h : 0 < D := by omega
    simp only [itinerary, List.sum_cons, ih (next_lt h B r x)]
    exact (merge B r x xs.sum h).1.symm

theorem itinerary_append (B : ℕ) {D r : ℕ} (hr : r < D) (xs ys : List ℕ) :
    itinerary B D r (xs ++ ys) = itinerary B D r xs ++ itinerary B D (next B D r xs.sum) ys := by
  induction xs generalizing r with
  | nil => simp [itinerary, (rest B hr).2]
  | cons x xs ih =>
    have h : 0 < D := by omega
    simp only [List.cons_append, itinerary, List.sum_cons, (merge B r x xs.sum h).2, ih (next_lt h B r x)]

/-- Reverse at the other end, reflecting the terminal cell. This returns
every port's allocation, not only their sum. -/
theorem reverse_itinerary (B : ℕ) {D r : ℕ} (hr : r < D) (xs : List ℕ) :
    itinerary B D (mirror D (next B D r xs.sum)) xs.reverse = (itinerary B D r xs).reverse := by
  induction xs generalizing r with
  | nil => simp [itinerary]
  | cons x xs ih =>
    have h : 0 < D := by omega
    have hm : mirror D (next B D (next B D r x) xs.sum) < D := by unfold mirror; omega
    have hrev := (reflect B xs.sum (next_lt h B r x)).2
    rw [List.reverse_cons, List.sum_cons, (merge B r x xs.sum h).2, itinerary_append B hm,
      List.sum_reverse, hrev, ih (next_lt h B r x)]
    simp only [itinerary, (reflect B x hr).1, List.reverse_cons]

theorem closed_itinerary (B : ℕ) {D r : ℕ} (hr : r < D) {xs : List ℕ} (he : xs.sum = D) :
    (itinerary B D r xs).sum = B ∧
    itinerary B D (mirror D r) xs.reverse = (itinerary B D r xs).reverse := by
  have h := reverse_itinerary B hr xs
  rw [he, (closed B hr).2] at h
  exact ⟨by rw [itinerary_sum B hr, he, (closed B hr).1], h⟩

/-- On any prefix the cross-multiplied discrepancy is strictly less than
one denominator in either direction, independent of the number of cuts. -/
theorem discrepancy (B : ℕ) {D r : ℕ} (hr : r < D) (xs : List ℕ) :
    let a := D * (itinerary B D r xs).sum
    a < B * xs.sum + D ∧ B * xs.sum < a + D := by
  rw [itinerary_sum B hr]
  have h := account B D r xs.sum
  have hs := next_lt (by omega : 0 < D) B r xs.sum
  dsimp only
  omega

#print axioms closed_itinerary
#print axioms discrepancy
#print axioms refine

end Holonics.Apportion
