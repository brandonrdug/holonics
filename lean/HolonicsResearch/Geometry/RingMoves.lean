import Mathlib

/-!
# A ring's chirp is a shear and its dilation by a unit is a boost, acting on the shift and the clock

[proved-standard] The source is the record of December 5
(`research/records/2026-12-05_THREE_ENGINES_FORCE_AN_ANALYTIC_THING_TO_BE_ALGEBRAIC_INVERSION_IS_CLOSURE_AND_A_RINGS_THREE_MOVES_ARE_THE_TURN_THE_NULL_LOCK_AND_THE_BOOST.md`,
§5). `HolonicsResearch/Geometry/ShiftClock` holds that Fourier exchanges a ring's shift and its clock. This module holds the two
other moves. On functions on a ring of `n` sites, the shift by `s` and the clock by `c` form a pair `(s, c)`.

What is proved.

1. **A chirp carries a shift to a shift with a clock** (`chirp_shift`): multiplying by the quadratic phase `ψ (a · a)` and then
   shifting by `s` is, up to the phase `ψ (−s · s)`, shifting by `s` and applying the clock by `2 s`. On the pair it acts as
   `(s, c) ↦ (s, c + 2 s)`: a shear. The chirp commutes with every clock (`chirp_clock`).
2. **A dilation by a unit scales the shift and inversely the clock** (`dilate_shift`, `dilate_clock`): on the pair it acts as
   `(s, c) ↦ (u · s, c · u⁻¹)`: a boost.

With Fourier's `(s, c) ↦ (c, −s)` these are the turn, the null lock and the boost by which
`Holonics.Compression.Landmark.SiteKind.siteKind` sorts a two-by-two transport, acting on a ring's states: Weil's representation
of the transports of determinant one. Every statement holds over any commutative ring with an additive character, with no root
of unity named and no float.

Limits. The generation of every transport of determinant one by the three moves, and the representation's phases as Gauss sums,
are not stated. A sum of two sites is a shift of one by the other and a product is a dilation of one by the other where it is a
unit; that reading is the record's and is not a statement here.

The computational object is the helical pair interaction: the shift and the clock are the pair of a ring's helix, and the three
moves are the cell holonomies that act on the pair. Of the winding guide's six general objects this is the helix, the pair and
cell holonomy; faces and placement, the tube and the tower stay attached.

Consumers: atlas `motion.chirp-shears-and-dilation-boosts-the-shift-clock-pair`; `motion.fourier-exchanges-shift-and-clock`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Geometry.RingMoves

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The shift by `s` sites. -/
def shiftBy (s : ZMod n) (f : ZMod n → R) : ZMod n → R := fun a => f (a - s)

/-- The clock by `c`: the phase `ψ (c · a)` at site `a`. -/
def clockBy (ψ : AddChar (ZMod n) R) (c : ZMod n) (f : ZMod n → R) : ZMod n → R := fun a => ψ (c * a) * f a

/-- The chirp: the quadratic phase `ψ (a · a)` at site `a`. -/
def chirp (ψ : AddChar (ZMod n) R) (f : ZMod n → R) : ZMod n → R := fun a => ψ (a * a) * f a

/-- The dilation by a unit `u`: the state read at `u⁻¹ · a`. -/
def dilate (u : (ZMod n)ˣ) (f : ZMod n → R) : ZMod n → R := fun a => f ((↑u⁻¹ : ZMod n) * a)

/-- [proved-standard] **A chirp carries a shift to a shift with a clock:** the shear `(s, c) ↦ (s, c + 2 s)`. -/
theorem chirp_shift (ψ : AddChar (ZMod n) R) (s : ZMod n) (f : ZMod n → R) :
    chirp ψ (shiftBy s f) = fun a => ψ (-(s * s)) * clockBy ψ (2 * s) (shiftBy s (chirp ψ f)) a := by
  funext a
  simp only [chirp, shiftBy, clockBy]
  rw [← mul_assoc, ← mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 2
  ring

/-- [proved-standard] The chirp commutes with every clock. -/
theorem chirp_clock (ψ : AddChar (ZMod n) R) (c : ZMod n) (f : ZMod n → R) :
    chirp ψ (clockBy ψ c f) = clockBy ψ c (chirp ψ f) := by
  funext a
  simp only [chirp, clockBy]
  ring

omit [CommRing R] in
/-- [proved-standard] **A dilation by a unit scales the shift:** `s ↦ u · s`. -/
theorem dilate_shift (u : (ZMod n)ˣ) (s : ZMod n) (f : ZMod n → R) :
    dilate u (shiftBy s f) = shiftBy ((u : ZMod n) * s) (dilate u f) := by
  funext a
  simp only [dilate, shiftBy]
  congr 1
  rw [mul_sub, ← mul_assoc, Units.inv_mul, one_mul]

/-- [proved-standard] **A dilation by a unit scales the clock inversely:** `c ↦ c · u⁻¹`. -/
theorem dilate_clock (ψ : AddChar (ZMod n) R) (u : (ZMod n)ˣ) (c : ZMod n) (f : ZMod n → R) :
    dilate u (clockBy ψ c f) = clockBy ψ (c * (↑u⁻¹ : ZMod n)) (dilate u f) := by
  funext a
  simp only [dilate, clockBy]
  rw [mul_assoc]

end Holonics.Geometry.RingMoves
