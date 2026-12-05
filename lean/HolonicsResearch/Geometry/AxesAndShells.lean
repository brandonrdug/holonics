import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Where twenty-four comes from: four axes each crossed once, two pairs of directions, and the radix where every boost is a turn

[proved-standard] Source: the record of December 5 on axes and shells
(`research/records/2026-12-05_WHERE_TWENTY_FOUR_COMES_FROM_FOUR_AXES_EACH_CROSSED_ONCE_TWO_PAIRS_OF_DIRECTIONS_AND_THE_RADIX_WHERE_EVERY_BOOST_IS_A_TURN.md`),
beside `Hodge/TwistChord`, whose embedded numbers use `Θ⁴ = 24` and `[S]² = 6w²`.

What is proved.

1. **Four axes, each crossed once** (`four_axes_each_once`): in a commutative ring, if `a² = b² = c² = d² = 0` then
   `(a + b + c + d)⁴ = 24·abcd`. Distributivity expands the power into `4⁴ = 256` words; a word that crosses an axis twice
   vanishes; commutativity collapses the `24` orderings of the four crossings into one. On a product of four elliptic curves the
   polarization is the sum of the four axis classes, and this is `Θ⁴ = 4!`.
2. **Two pairs** (`pair_of_axes`, `two_pairs`, `two_pairs_is_four_axes`, `choose_times_factorials`): `(a + b)² = 2ab` and
   `(a + b)³ = 0`; for `A³ = B³ = 0`, `(A + B)⁴ = 6·A²B²`; grouping the four axes as two pairs gives `6·(2ab)(2cd) = 24·abcd`,
   and `C(4, 2)·2!·2! = 4!`. The `6` is the number of ways to split four directions into the two a surface spans and the two its
   pushed copy spans: it is the `6` of `[S]² = 6w²`.
3. **Every boost is a turn exactly at the divisors of 24** (`every_unit_turns_at_24`, `radix_of_turns`): every unit of `ℤ/24`
   squares to one, and for `1 ≤ n ≤ 100` every unit of `ℤ/n` squares to one exactly when `n ∣ 24`. So **every prime above three
   squares to one modulo 24** (`prime_square_color`).
4. **From five on, a prime brings a wheel** (`two_is_not_a_turn`): for a prime `p ≥ 5` the dilation by `2` is not its own
   inverse, `2² ≠ 1` in `ℤ/p`; the unit group of `ℤ/p` is a wheel of `p − 1` colors with boosts that are not turns. The primes
   two and three alone have unit groups (modulo `8` and `3`) made of turns.
5. **A dilation's shell** (`dilation_shell`, `prime_shell`): multiplication by `k` on a fourfold (eight real directions) has
   `k⁸` points over each point; for a prime `p` the points of exact order `p` number `p⁸ − 1`.

Sources, `from training`: the polarization of a product of elliptic curves and `Θ^g = g!`; `[k]*Θ ≡ k²Θ`. The rest is written
here.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Geometry.AxesAndShells

/-- [proved-standard] **Four axes, each crossed once:** `(a + b + c + d)⁴ = 24·abcd` when each square is zero. -/
theorem four_axes_each_once {R : Type*} [CommRing R] (a b c d : R) (ha : a ^ 2 = 0) (hb : b ^ 2 = 0) (hc : c ^ 2 = 0)
    (hd : d ^ 2 = 0) : (a + b + c + d) ^ 4 = 24 * (a * b * c * d) := by
  have ha3 : a ^ 3 = 0 := by rw [pow_succ, ha, zero_mul]
  have hb3 : b ^ 3 = 0 := by rw [pow_succ, hb, zero_mul]
  have hc3 : c ^ 3 = 0 := by rw [pow_succ, hc, zero_mul]
  have hd3 : d ^ 3 = 0 := by rw [pow_succ, hd, zero_mul]
  have ha4 : a ^ 4 = 0 := by rw [pow_succ, ha3, zero_mul]
  have hb4 : b ^ 4 = 0 := by rw [pow_succ, hb3, zero_mul]
  have hc4 : c ^ 4 = 0 := by rw [pow_succ, hc3, zero_mul]
  have hd4 : d ^ 4 = 0 := by rw [pow_succ, hd3, zero_mul]
  ring_nf
  simp only [ha, hb, hc, hd, ha3, hb3, hc3, hd3, ha4, hb4, hc4, hd4, zero_mul, mul_zero, add_zero]

/-- [proved-standard] **A pair of axes:** `(a + b)² = 2ab` and `(a + b)³ = 0` when each square is zero. -/
theorem pair_of_axes {R : Type*} [CommRing R] (a b : R) (ha : a ^ 2 = 0) (hb : b ^ 2 = 0) :
    (a + b) ^ 2 = 2 * (a * b) ∧ (a + b) ^ 3 = 0 := by
  constructor
  · linear_combination ha + hb
  · linear_combination (a + 3 * b) * ha + (3 * a + b) * hb

/-- [proved-standard] **Two pairs:** `(A + B)⁴ = 6·A²B²` when each cube is zero. -/
theorem two_pairs {R : Type*} [CommRing R] (A B : R) (hA : A ^ 3 = 0) (hB : B ^ 3 = 0) :
    (A + B) ^ 4 = 6 * (A ^ 2 * B ^ 2) := by
  linear_combination (A + 4 * B) * hA + (4 * A + B) * hB

/-- [proved-standard] **Two pairs are four axes:** `6·(2ab)·(2cd) = 24·abcd`. -/
theorem two_pairs_is_four_axes {R : Type*} [CommRing R] (a b c d : R) (ha : a ^ 2 = 0) (hb : b ^ 2 = 0)
    (hc : c ^ 2 = 0) (hd : d ^ 2 = 0) : (a + b + (c + d)) ^ 4 = 24 * (a * b * c * d) := by
  obtain ⟨h1, h2⟩ := pair_of_axes a b ha hb
  obtain ⟨h3, h4⟩ := pair_of_axes c d hc hd
  rw [two_pairs (a + b) (c + d) h2 h4, h1, h3]
  ring

/-- [proved-standard] `C(4, 2)·2!·2! = 4!`. -/
theorem choose_times_factorials : Nat.choose 4 2 * Nat.factorial 2 * Nat.factorial 2 = Nat.factorial 4 := by
  decide

/-- [proved-standard] **Every unit of `ℤ/24` squares to one.** -/
theorem every_unit_turns_at_24 : ∀ a < 24, Nat.Coprime a 24 → a * a % 24 = 1 := by
  decide

/-- [proved-standard] **Every boost is a turn exactly at the divisors of 24** (for `1 ≤ n ≤ 100`). -/
theorem radix_of_turns : ∀ n ≤ 100, 1 ≤ n → ((∀ a < n, Nat.Coprime a n → a * a % n = 1 % n) ↔ n ∣ 24) := by
  decide

/-- [proved-standard] **Every prime above three squares to one modulo 24.** -/
theorem prime_square_color (p : ℕ) (hp : p.Prime) (h3 : 3 < p) : p ^ 2 % 24 = 1 := by
  have h2' : p % 2 ≠ 0 := by
    intro h
    have : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases hp.eq_one_or_self_of_dvd 2 this with h' | h' <;> omega
  have h3' : p % 3 ≠ 0 := by
    intro h
    have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases hp.eq_one_or_self_of_dvd 3 this with h' | h' <;> omega
  have key : ∀ r < 24, r % 2 ≠ 0 → r % 3 ≠ 0 → r * r % 24 = 1 := by decide
  have hr2 : p % 24 % 2 = p % 2 := Nat.mod_mod_of_dvd p (by norm_num)
  have hr3 : p % 24 % 3 = p % 3 := Nat.mod_mod_of_dvd p (by norm_num)
  rw [pow_two, Nat.mul_mod]
  exact key (p % 24) (Nat.mod_lt _ (by norm_num)) (by rw [hr2]; exact h2') (by rw [hr3]; exact h3')

/-- [proved-standard] **From five on, a prime brings a wheel:** the dilation by two is not a turn. -/
theorem two_is_not_a_turn (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) : (2 : ZMod p) ^ 2 ≠ 1 := by
  intro h
  have h3 : ((3 : ℕ) : ZMod p) = 0 := by
    have : (2 : ZMod p) ^ 2 - 1 = 3 := by ring
    rw [h, sub_self] at this
    exact_mod_cast this.symm
  rw [ZMod.natCast_eq_zero_iff] at h3
  have := Nat.le_of_dvd (by norm_num) h3
  omega

/-- [proved-standard] **A dilation's shell:** multiplication by `k` on eight real directions has `k⁸` points over each point. -/
theorem dilation_shell (k : ℕ) [NeZero k] : Fintype.card (Fin 8 → ZMod k) = k ^ 8 := by
  simp [ZMod.card]

/-- [proved-standard] **A prime's shell:** the points of exact order `p` (the nonzero ones) number `p⁸ − 1`. -/
theorem prime_shell (p : ℕ) [Fact p.Prime] :
    (Finset.univ.filter (fun v : Fin 8 → ZMod p => v ≠ 0)).card = p ^ 8 - 1 := by
  rw [Finset.filter_ne' Finset.univ (0 : Fin 8 → ZMod p), Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, dilation_shell]

end Holonics.Geometry.AxesAndShells
