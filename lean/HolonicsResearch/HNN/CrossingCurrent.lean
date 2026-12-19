import HolonicsResearch.HNN.OrderedContact
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Circulation at a historical cut

Rows record distinctions made before the cut. Columns record events after it.
Keep both marginals and the mass. Then the discrepancy from independence
is an integral current on the bipartite graph. On this graph with no
faces the divergence-free part is harmonic. Attaching faces changes that
interpretation. No inference about the reason for an association enters
the calculation.

Counts live in ℤ here so that directions can be subtracted. In the machine
the two products of a minor are compared before subtracting. The scale of
the current is the square of the scale of the table.
-/

namespace Holonics.CrossingCurrent
open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

def row (m : I → J → ℤ) (i : I) := ∑ j, m i j
def col (m : I → J → ℤ) (j : J) := ∑ i, m i j
def mass (m : I → J → ℤ) := ∑ i, row m i
def current (m : I → J → ℤ) (i : I) (j : J) := mass m * m i j - row m i * col m j

variable (m : I → J → ℤ)

theorem by_columns : ∑ j, col m j = mass m := by
  unfold col mass row
  rw [sum_comm]

theorem no_source (i : I) : row (current m) i = 0 := by
  simp only [row, current, sum_sub_distrib, ← mul_sum, by_columns]
  ring

theorem no_sink (j : J) : col (current m) j = 0 := by
  unfold col current
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul]
  exact sub_self _

/-- In particular, adding arbitrary source and destination potentials cannot
change the reading taken against the current. -/
theorem orthogonal (u : I → ℤ) (v : J → ℤ) :
    ∑ i, ∑ j, (u i - v j) * current m i j = 0 := by
  have hr : ∀ i, ∑ j, current m i j = 0 := no_source m
  have hc : ∀ j, ∑ i, current m i j = 0 := no_sink m
  simp only [sub_mul, sum_sub_distrib]
  rw [sum_comm (f := fun i j => v j * current m i j)]
  simp only [← mul_sum, hr, hc, mul_zero, sum_const_zero, sub_zero]

def minor (a b c d : ℤ) := a*d - b*c

/-- Each directed entry is the sum of all its oriented rectangles. -/
theorem rectangles (i : I) (j : J) :
    (∑ k, ∑ l, minor (m i j) (m i l) (m k j) (m k l)) = current m i j := by
  simp only [minor, current, mass, row, col, sum_sub_distrib, ← mul_sum, ← sum_mul]
  ring

/-- A common scalar channel across a cut has no such current. -/
theorem separable (u : I → ℤ) (v : J → ℤ) (i : I) (j : J) :
    current (fun a b => u a * v b) i j = 0 := by
  rw [← rectangles]
  exact sum_eq_zero fun k _ => sum_eq_zero fun l _ => by dsimp [minor]; ring

/-- Conversely the marginals provide one integral channel after a *specified*
scaling, even when the unscaled shares require fractions. -/
theorem lift_iff : (∀ i j, current m i j = 0) ↔
    ∀ i j, mass m * m i j = row m i * col m j := by
  simp only [current, sub_eq_zero]

/-- A physical merge of ports sums their currents, including the cancellations.
The rows and columns retain their original exposure to the rest of the table. -/
theorem project (a : Finset I) (b : Finset J) :
    mass m * (∑ i ∈ a, ∑ j ∈ b, m i j) -
      (∑ i ∈ a, row m i) * (∑ j ∈ b, col m j) =
      ∑ i ∈ a, ∑ j ∈ b, current m i j := by
  simp only [current, sum_sub_distrib, ← mul_sum, ← sum_mul]

theorem projection_bound (a : Finset I) (b : Finset J) :
    |mass m * (∑ i ∈ a, ∑ j ∈ b, m i j) -
      (∑ i ∈ a, row m i) * (∑ j ∈ b, col m j)| ≤
      ∑ i ∈ a, ∑ j ∈ b, |current m i j| := by
  rw [project]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)

/-- A finite interaction. One part keeps a measured path. The other crosses
its two marginals independently. The new unit is (keep + mix) times the old mass.
The ratio of currents per squared mass changes by keep / (keep + mix). -/
def friction (keep mix : ℤ) (i : I) (j : J) :=
  keep * mass m * m i j + mix * row m i * col m j

theorem friction_row (k b : ℤ) (i : I) :
    row (friction m k b) i = (k+b) * mass m * row m i := by
  simp only [row, friction, sum_add_distrib, ← mul_sum, by_columns]
  ring

theorem friction_col (k b : ℤ) (j : J) :
    col (friction m k b) j = (k+b) * mass m * col m j := by
  unfold col friction
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum]
  change _ + b * mass m * _ = _
  unfold col
  ring

theorem friction_mass (k b : ℤ) :
    mass (friction m k b) = (k+b) * mass m ^ 2 := by
  unfold mass
  simp_rw [friction_row]
  rw [← mul_sum]
  unfold mass
  ring

theorem friction_current (k b : ℤ) (i : I) (j : J) :
    current (friction m k b) i j = k * (k+b) * mass m ^ 2 * current m i j := by
  unfold current
  rw [friction_mass, friction_row, friction_col]
  unfold friction
  ring

/-- The ordered contact of two count columns reads precisely the minor. -/
theorem contact (p q : Bool → ℤ) :
    (OrderedContact.read [p,q]).area false true =
      minor (p false) (p true) (q false) (q true) := by
  simp [OrderedContact.join, OrderedContact.atom, OrderedContact.one, minor]

/-- Pool a branch back into its parent. The sign of this minor decides
whether adding the branch raised the share of the observed event. -/
theorem withdraw (hits total other rest : ℤ) :
    hits * (total+rest) - total * (hits+other) =
      minor hits (total-hits) other (rest-other) := by
  unfold minor
  ring

/-- A minor can disappear after pooling even though both children carry
a signal. Withdrawing both distinctions would be silent at this resolution. -/
theorem cancellation (n : ℤ) (h : n ≠ 0) :
    minor n 0 0 n ≠ 0 ∧ minor 0 n n 0 ≠ 0 ∧ minor (n+0) (0+n) (0+n) (n+0) = 0 := by
  simp [minor, h]

/-- At a fixed block length, equal marginals and zero current suffice
for equal joint counts. Nonzero mass is essential to this cancellation. -/
theorem balanced (nz : mass m ≠ 0) (flat : ∀ i j, current m i j = 0)
    (hr : ∀ i k, row m i = row m k) (hc : ∀ j l, col m j = col m l) (i k : I) (j l : J) :
    m i j = m k l := by
  have law := (lift_iff m).mp flat
  apply mul_left_cancel₀ nz
  rw [law, law, hr i k, hc j l]

/-- The circular word 0011 visits every pair exactly once. Every
length-three window has its last bit opposite its first. The next
bit is invisible to the middle one and certain from the earlier one. -/
def triples (a _b : Bool) (c : Bool) : ℤ :=
  if c == !a then 1 else 0

theorem phase_loss :
    (∀ b c, triples false b c + triples true b c = 1) ∧
    (∀ a b c, triples a b c = 1 ↔ c = !a) ∧
    (∀ b, minor (triples false b false) (triples false b true)
      (triples true b false) (triples true b true) = -1) := by decide

/-- The C orientation check uses the weight and the weighted rank.
Reversing two distinct ranks reverses this exact area. -/
theorem order (a b i j : ℤ) :
    minor a (a*i) b (b*j) = a*b*(j-i) := by unfold minor; ring

#print axioms rectangles
#print axioms orthogonal
#print axioms projection_bound
#print axioms friction_current
#print axioms contact

end Holonics.CrossingCurrent
