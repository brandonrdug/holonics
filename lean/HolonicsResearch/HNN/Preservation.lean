import HolonicsResearch.HNN.OrderedContact
import Mathlib.Data.Nat.Size

/-!
# When the finer receiver can earn its place

The whole ordered contact loses the order of two opposite excursions.
Two halves can suffice. A forecast made before the world arrives can witness
the need for a cut. This file gives a constructive bound for repairing a
vote after an arbitrary finite deficit, and the positivity of the integer
two-way transfer used to price the ages of the wave.

The bounds concern votes before expiry and a single pair of receivers.
They assume neither that an observation is sampled independently nor that
a trained reader will predict the new world correctly.
-/

namespace Holonics.OrderedContact

variable {ι : Type*}

/-- The first half separates the collision whenever the two increments span
a plane. Read the area at just one pair of coordinates. -/
theorem one_cut_separates (a b : ι → ℤ) (i j : ι)
    (h : a i * b j ≠ a j * b i) :
    read [a,b,b,a] = read [b,a,a,b] ∧
    (read [a,b]).area i j ≠ (read [b,a]).area i j := by
  constructor
  · simpa using nested_collision a b []
  · simp [join, atom, one]
    rw [mul_comm (b i), mul_comm (b j)]
    omega

/-- A single continuation label cannot give the two different answers from
this summary, even after an arbitrary identical continuation. -/
theorem uncut_must_miss {Y : Type*} (a b : ι → ℤ) (w : List (ι → ℤ))
    (answer : Passage ι → Y) (left right : Y) (distinct : left ≠ right) :
    answer (read ([a,b,b,a] ++ w)) ≠ left ∨ answer (read ([b,a,a,b] ++ w)) ≠ right := by
  rw [nested_collision]
  by_cases h : answer (read ([b,a,a,b] ++ w)) = left
  · exact Or.inr (h ▸ distinct)
  · exact Or.inl h

/-- The extra prediction must save more errors than the length of the
counter of decisive comparisons. -/
def keep (wins losses : ℕ) : Prop :=
  losses + (wins + losses).size < wins

theorem flipped_witnesses {wins losses n : ℕ} (hn : n ≤ wins) :
    keep (wins-n) (losses+n) ↔ losses + (wins+losses).size + 2*n < wins := by
  unfold keep
  rw [show wins-n+(losses+n) = wins+losses by omega]
  omega

private theorem linear_le_power (n : ℕ) : 4*(n+1) ≤ 2^(n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n.succ+2 = (n+2)+1 by omega, pow_succ]
    omega

/-- A finite number of contrary rows cannot permanently disqualify a
proposal. This bound is sufficient and intentionally conservative. -/
theorem repair_after_losses {wins losses : ℕ} (h : 3*losses + 4 ≤ wins) : keep wins losses := by
  have hpow := linear_le_power (wins-losses-3)
  have hs : Nat.size (wins+losses) ≤ wins-losses-3+2 := Nat.size_le.mpr (by omega)
  unfold keep
  omega

/-- One direction and its opposite can exchange a scaled part of xy/(x+y).
Neither direction is starved by the integer release, even at full coupling. -/
theorem split_stays_open {x y gain unit : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hq : 0 < unit) (hg : gain ≤ unit) :
    let m := x*y/(x+y)*gain/unit
    (0 < x-m ∧ 0 < y-m) ∧ (x-m)+(y+m) = x+y ∧ (x+m)+(y-m) = x+y := by
  have a : x*y/(x+y) < x :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.mul_lt_mul_of_pos_left (by omega) hx)
  have b : x*y/(x+y) < y := by
    rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm x y]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hy
  have c : x*y/(x+y)*gain/unit ≤ x*y/(x+y) := by
    rw [Nat.div_le_iff_le_mul hq]
    have hh := Nat.mul_le_mul_left (x*y/(x+y)) hg
    omega
  dsimp only
  omega

#print axioms one_cut_separates
#print axioms uncut_must_miss
#print axioms flipped_witnesses
#print axioms repair_after_losses
#print axioms split_stays_open

end Holonics.OrderedContact
