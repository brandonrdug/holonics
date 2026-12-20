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

section Through

/-! A middle observation defines one table per fibre. The outside
current contains a part passing through the middle and a part still
present after that middle observation is fixed. Keep the two parts
separate even when their sum is zero. -/

variable {Y : Type*} [Fintype Y] (t : Y → I → J → ℤ)

def across (i : I) (j : J) := ∑ y, t y i j
def entering (i : I) (y : Y) := row (t y) i
def leaving (y : Y) (j : J) := col (t y) j

omit [Fintype I] in
theorem across_row (i : I) : row (across t) i = ∑ y, row (t y) i := by
  unfold row across
  rw [sum_comm]

omit [Fintype J] in
theorem across_col (j : J) : col (across t) j = ∑ y, col (t y) j := by
  unfold col across
  rw [sum_comm]

theorem across_mass : mass (across t) = ∑ y, mass (t y) := by
  unfold mass
  simp_rw [across_row]
  rw [sum_comm]

theorem inward (i : I) (y : Y) :
    current (entering t) i y =
      mass (across t) * row (t y) i - row (across t) i * mass (t y) := by
  have hr (a : I) : row (entering t) a = row (across t) a := (across_row t a).symm
  have hz : mass (entering t) = mass (across t) := sum_congr rfl fun a _ => hr a
  rw [current, hr, hz]
  rfl

theorem outward (y : Y) (j : J) :
    current (leaving t) y j =
      mass (across t) * col (t y) j - mass (t y) * col (across t) j := by
  have hr (a : Y) : row (leaving t) a = mass (t a) := by_columns (t a)
  have hc : col (leaving t) j = col (across t) j := (across_col t j).symm
  have hz : mass (leaving t) = mass (across t) :=
    (sum_congr rfl fun a _ => hr a).trans (across_mass t).symm
  rw [current, hr, hc, hz]
  rfl

/-- Clear the intermediate masses using one common multiple d.
Only the populated middle states are needed. The w may be different
at every state. No uniformity or Markov assumption enters the law. -/
theorem through (w : Y → ℤ) (d : ℤ) (hw : ∀ y, w y * mass (t y) = d)
    (i : I) (j : J) :
    (∑ y, w y * (current (entering t) i y * current (leaving t) y j +
        mass (across t) ^ 2 * current (t y) i j)) =
      d * mass (across t) * current (across t) i j := by
  have one (y : Y) : w y * (current (entering t) i y * current (leaving t) y j +
        mass (across t) ^ 2 * current (t y) i j) =
      d * (mass (across t) ^ 2 * t y i j -
        mass (across t) * col (across t) j * row (t y) i -
        mass (across t) * row (across t) i * col (t y) j +
        row (across t) i * col (across t) j * mass (t y)) := by
    rw [inward, outward, current, ← hw y]
    ring
  simp_rw [one]
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← across_row, ← across_col,
    ← across_mass, current]
  change d * (_ * across t i j - _ - _ + _) = _
  ring

/-- Where the coarse route cannot transmit the observed distinction,
there must be a finer cut with a nonzero current. Looking at one
direction of the middle observation alone can miss it. -/
theorem hidden (w : Y → ℤ) (d : ℤ) (hw : ∀ y, w y * mass (t y) = d)
    (hd : d ≠ 0) (hz : mass (across t) ≠ 0) (i : I) (j : J)
    (lost : ∀ y, current (entering t) i y * current (leaving t) y j = 0)
    (seen : current (across t) i j ≠ 0) :
    ∃ y, current (t y) i j ≠ 0 := by
  by_contra! all
  have eq := through t w d hw i j
  simp only [lost, all, mul_zero, add_zero, sum_const_zero] at eq
  exact mul_ne_zero (mul_ne_zero hd hz) seen eq.symm

end Through

#print axioms rectangles
#print axioms orthogonal
#print axioms projection_bound
#print axioms friction_current
#print axioms contact
#print axioms through
#print axioms hidden

end Holonics.CrossingCurrent
