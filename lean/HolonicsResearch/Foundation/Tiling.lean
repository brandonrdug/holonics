import Mathlib
import HolonicsResearch.Foundation.Sufficiency

/-!
# A square of moves closes up to a screw by twice the lag, a tile's carry is a 2-cocycle, residues of coprime periods carry a turn axis by axis, and the twiddle is the carry's phase

Source: the record
`2026-12-01_A_SQUARE_CLOSES_UP_TO_A_GYRATION_A_CARRY_IS_THE_CURVATURE_OF_THE_SQUARE_TWO_TILE_AXES_MAKE_AND_ONLY_COPRIME_TILES_ARE_FLAT.md`
(atlas `helical.square-closes-up-to-the-screw`, `radix.carry-cocycle-flat-on-coprime-residues`,
`radix.twiddle-is-the-carrys-phase`). The moves `copy` and `reverse` are `Foundation/Sufficiency`'s; the gyrogroup
and its curvature return are `Geometry/Gyrogroup` and `Physics/Spacetime/WignerGeneral`; the carry inside one prime
and none across is `radix.carry-inside-a-prime-none-across`.

What is proved.

1. **A square of place moves closes up to its commutator** (`square_closes_up_to_screw`, `commutator_is_screw`):
   copy at lag `d` after a reversal equals the screw by `2d` after the reversal after the copy; the commutator of
   the screw and the dyad is the screw twice, a place operator that maps no symbol.
2. **A tile's carry is a 2-cocycle** (`carry_cocycle`): the carry `⌊(a + b)/n⌋` of the division chart
   `x = n q + r` satisfies the cocycle identity, which is the associativity of the sum it carries.
3. **Residues of coprime periods carry a turn axis by axis** (`crt_turn`): through the Chinese remainder chart a
   translation of the ring of `m n` places is a translation of each ring alone.
4. **The twiddle is the carry's phase** (`twiddle_split`, `coprime_split_no_twiddle`): where `ω^(N₁N₂) = 1`, the
   division chart splits `ω^(n k)` into the two axes' own factors and a cross factor `ω^(n₂ k₁)`; the residue chart
   of coprime periods splits it into the two axes' factors alone.

Limits: item 2 is stated on the naturals for any `n > 0`; the statement that the carry's class has order
`gcd(m, n)` is read on the 25 pairs `2 ≤ m, n ≤ 6` in the record's receipt, not proved here.

Computational object: the helical pair interaction; the helix (screw and dyad), faces and placement (a move's
place), cell holonomy (a square's return) and the tube (a tiling's axes).

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Tiling

open Holonics.Sufficiency

/-- [proved] Copy after a reversal is the screw by twice the lag after the reversal after the copy. -/
theorem square_closes_up_to_screw (a d j : ℤ) :
    copy d (reverse a j) = copy (2 * d) (reverse a (copy d j)) := by
  unfold copy reverse
  ring

/-- [proved] The commutator of the screw by `d` and the dyad is the screw by `2d`. -/
theorem commutator_is_screw (a d j : ℤ) :
    copy d (reverse a (copy (-d) (reverse a j))) = copy (2 * d) j := by
  unfold copy reverse
  ring

/-- [proved] The division chart's carry is a 2-cocycle: both orders of carrying a three-term sum agree. -/
theorem carry_cocycle (n a b c : ℕ) (hn : 0 < n) :
    (a + b) / n + ((a + b) % n + c) / n = (b + c) / n + (a + (b + c) % n) / n := by
  have h1 : (a + b) / n + ((a + b) % n + c) / n = (a + b + c) / n := by
    have e : a + b + c = ((a + b) % n + c) + n * ((a + b) / n) := by
      have := Nat.mod_add_div (a + b) n
      linarith
    rw [e, Nat.add_mul_div_left _ _ hn]
    ring
  have h2 : (b + c) / n + (a + (b + c) % n) / n = (a + b + c) / n := by
    have e : a + b + c = (a + (b + c) % n) + n * ((b + c) / n) := by
      have := Nat.mod_add_div (b + c) n
      linarith
    rw [e, Nat.add_mul_div_left _ _ hn]
    ring
  rw [h1, h2]

/-- [proved] Through the residues of coprime periods a translation is a translation of each ring alone. -/
theorem crt_turn {m n : ℕ} (h : m.Coprime n) (x d : ZMod (m * n)) :
    ZMod.chineseRemainder h (x + d) = ZMod.chineseRemainder h x + ZMod.chineseRemainder h d :=
  map_add _ _ _

/-- [proved] The division chart splits a root's power into the axes' own factors and the twiddle `ω^(n₂ k₁)`. -/
theorem twiddle_split {M : Type*} [CommMonoid M] (ω : M) (N₁ N₂ n₁ n₂ k₁ k₂ : ℕ)
    (hω : ω ^ (N₁ * N₂) = 1) :
    ω ^ ((N₂ * n₁ + n₂) * (k₁ + N₁ * k₂)) =
      (ω ^ N₂) ^ (n₁ * k₁) * ω ^ (n₂ * k₁) * (ω ^ N₁) ^ (n₂ * k₂) := by
  have e : (N₂ * n₁ + n₂) * (k₁ + N₁ * k₂) =
      N₂ * (n₁ * k₁) + n₂ * k₁ + N₁ * (n₂ * k₂) + N₁ * N₂ * (n₁ * k₂) := by ring
  rw [e, pow_add, pow_mul ω (N₁ * N₂) (n₁ * k₂), hω, one_pow, mul_one, pow_add, pow_add,
    pow_mul ω N₂ (n₁ * k₁), pow_mul ω N₁ (n₂ * k₂)]

/-- [proved] The residue chart of coprime periods splits a root's power into the axes' own factors alone. -/
theorem coprime_split_no_twiddle {M : Type*} [CommMonoid M] (ω : M) (N₁ N₂ n₁ n₂ k₁ k₂ u v s t : ℕ)
    (hω : ω ^ (N₁ * N₂) = 1) (hu : N₂ * u = 1 + N₁ * s) (hv : N₁ * v = 1 + N₂ * t) :
    ω ^ ((N₂ * n₁ + N₁ * n₂) * (N₂ * u * k₁ + N₁ * v * k₂)) =
      (ω ^ N₂) ^ (n₁ * k₁) * (ω ^ N₁) ^ (n₂ * k₂) := by
  have e : (N₂ * n₁ + N₁ * n₂) * (N₂ * u * k₁ + N₁ * v * k₂) =
      N₂ * (n₁ * k₁) + N₁ * (n₂ * k₂) +
        N₁ * N₂ * (s * n₁ * k₁ + t * n₂ * k₂ + v * n₁ * k₂ + u * n₂ * k₁) := by
    zify at hu hv ⊢
    linear_combination (↑N₂ * ↑n₁ * ↑k₁ : ℤ) * hu + (↑N₁ * ↑n₂ * ↑k₂ : ℤ) * hv
  rw [e, pow_add, pow_mul ω (N₁ * N₂), hω, one_pow, mul_one, pow_add, pow_mul ω N₂ (n₁ * k₁),
    pow_mul ω N₁ (n₂ * k₂)]

end Holonics.Tiling
