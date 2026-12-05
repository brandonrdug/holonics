import Mathlib
import HolonicsResearch.EllipticCurve.ConicPlaces

/-!
# The symbol of two whole numbers at every place, and the product over every place is one

[proved-standard] Source: the record of December 5 on the symbols over every place
(`research/records/2026-12-05_THE_SYMBOLS_OF_TWO_NUMBERS_OVER_EVERY_PLACE_MULTIPLY_TO_ONE_AND_THE_PLACE_TWO_CARRIES_THE_SIGN_THE_ODD_PLACES_LEAVE.md`),
step 4a of landmark 4 of the plan for the five statements. The symbol of two nonzero whole numbers `a` and `b` is read at
each place by its formulas (Serre, *A Course in Arithmetic*, III.1, cited from training):

* at the real place it is `−1` exactly when both are negative (`symInf`);
* at an odd prime `p`, with `a = p^α·u` and `b = p^β·v`, it is `(−1)^(α·β·(p−1)/2)·(u | p)^β·(v | p)^α` (`symOdd`);
* at the place two, with `a = 2^α·u` and `b = 2^β·v`, it is the sign of `u` and `v` on the ring of four (`−1` exactly when both
  are `3 mod 4`) times `χ₈(v)^α·χ₈(u)^β` (`symTwo`).

What is proved.

1. **Each symbol is symmetric and multiplies in each slot** (`symInf_mul`, `symTwo_mul`, `symOdd_mul`, `symAll_mul`, the
   `_comm` lemmas), from the unit part's multiplying (`unitPart_mul`) and the Legendre symbol's, `χ₈`'s and the ring of four's.
2. **The product over every place is one at the generators**: `−1`, `2` and the odd primes (`reciprocal_gen`). For two distinct
   odd primes it is quadratic reciprocity (`reciprocal_prime_prime`, the case `kinds_of_two_rings_multiply_to_one` of
   `EllipticCurve/ConicPlaces` with the place two read by its own formula); with `−1` it is `legendreSym.at_neg_one`, with `2`
   `legendreSym.at_two`; for a prime with itself the place two and the prime cancel.
3. **Hilbert's reciprocity for whole numbers** (`product_formula`, `product_formula'`): for nonzero `a` and `b` the product
   over the real place, the place two and every odd prime is one, by multiplying from the generators. `neg_one_three` shows one
   case where the sign is not one locally: for `−1` and `3` the prime three and the place two both read `−1`.

4. **The symbol is solvability at an odd prime** (`lift_root`, `lift_conic_point`, `symOdd_unit_point`, `point_iff_square`,
   `symOdd_once_iff`): Hensel's step lifts a point of `a·x² + b·y² = 1` on the ring of `p` to the `p`-adic integers, so where
   `p` divides neither coefficient the symbol is one and the conic has a point; where `p` divides one coefficient once,
   `(p·u, v)_p = (v | p)` and it is one exactly when `p·u·x² + v·y² = z²` has a primitive `p`-adic point.

Limits: solvability at the place two is in `EllipticCurve/PlaceTwo` (both coefficients odd, or one carrying two once); with `p`
in both coefficients it is not stated; Hasse and Minkowski's theorem is not stated.

Computational object: a pair of numbers read at every place, each place a receiver whose receipt is a sign. No sign is global:
every receipt can be `−1` alone, and the receipts multiply to one.

Consumers: atlas `bsd.symbols-over-every-place-multiply-to-one`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.EllipticCurve.PlaceSymbols

open ZMod

/-! ## 1. The parts of a number at a prime -/

/-- [definition] The unit part of `a` at `p`: `a` with every factor `p` taken out. -/
def unitPart (p : ℕ) (a : ℤ) : ℤ := a / (p : ℤ) ^ padicValInt p a

section Prime

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
theorem eq_pow_mul_unitPart (a : ℤ) : a = (p : ℤ) ^ padicValInt p a * unitPart p a :=
  (Int.mul_ediv_cancel' (padicValInt_dvd a)).symm

theorem unitPart_mul {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    unitPart p (a * b) = unitPart p a * unitPart p b := by
  have hpow : ((p : ℤ) ^ (padicValInt p a + padicValInt p b)) ≠ 0 :=
    pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.out.ne_zero)
  have key : a * b = (p : ℤ) ^ (padicValInt p a + padicValInt p b) * (unitPart p a * unitPart p b) := by
    conv_lhs => rw [eq_pow_mul_unitPart (p := p) a, eq_pow_mul_unitPart (p := p) b]
    ring
  rw [unitPart, padicValInt.mul ha hb, key, Int.mul_ediv_cancel_left _ hpow]

theorem unitPart_not_dvd {a : ℤ} (ha : a ≠ 0) : ¬ (p : ℤ) ∣ unitPart p a := by
  rintro ⟨c, hc⟩
  have h : (p : ℤ) ^ (padicValInt p a + 1) ∣ a := ⟨c, by
    conv_lhs => rw [eq_pow_mul_unitPart (p := p) a, hc]
    ring⟩
  rcases (padicValInt_dvd_iff (p := p) _ a).mp h with h0 | hle
  · exact ha h0
  · omega

omit hp in
theorem unitPart_of_not_dvd {a : ℤ} (h : ¬ (p : ℤ) ∣ a) : unitPart p a = a := by
  rw [unitPart, padicValInt.eq_zero_of_not_dvd h, pow_zero, Int.ediv_one]

theorem unitPart_self : unitPart p p = 1 := by
  have h1 : padicValInt p (p : ℤ) = 1 := padicValInt.self hp.out.one_lt
  rw [unitPart, h1, pow_one, Int.ediv_self (Int.natCast_ne_zero.mpr hp.out.ne_zero)]

end Prime

/-! ## 2. The symbol at each place -/

/-- [definition] The symbol at the real place: `−1` exactly when both numbers are negative. -/
def symInf (a b : ℤ) : ℤ := if a < 0 ∧ b < 0 then -1 else 1

/-- [definition] The sign two odd numbers fix on the ring of four: `−1` exactly when both are `3 mod 4`. -/
def sgnFour (u v : ℤ) : ℤ := if u % 4 = 3 ∧ v % 4 = 3 then -1 else 1

/-- [definition] The symbol at the place two: the unit parts read on the ring of four and, against the other number's count of
twos, on the ring of eight. -/
def symTwo (a b : ℤ) : ℤ :=
  sgnFour (unitPart 2 a) (unitPart 2 b) * χ₈ (unitPart 2 b : ZMod 8) ^ padicValInt 2 a *
    χ₈ (unitPart 2 a : ZMod 8) ^ padicValInt 2 b

/-- [definition] The symbol at an odd prime `p`: the sign `(−1)^(α·β·(p−1)/2)` of the two counts of `p`, and each unit part's
Legendre symbol raised to the other number's count. -/
def symOdd (p : ℕ) (a b : ℤ) : ℤ :=
  if h : p.Prime then
    haveI := Fact.mk h
    (-1) ^ (padicValInt p a * padicValInt p b * (p / 2)) * legendreSym p (unitPart p a) ^ padicValInt p b *
      legendreSym p (unitPart p b) ^ padicValInt p a
  else 1

/-- [definition] The symbol over the real place, the place two and the odd primes of `S`. -/
def symAll (S : Finset ℕ) (a b : ℤ) : ℤ := symInf a b * symTwo a b * ∏ p ∈ S, symOdd p a b

/-! ## 3. Each symbol is symmetric and multiplies in each slot -/

theorem symInf_comm (a b : ℤ) : symInf a b = symInf b a := by
  unfold symInf; simp only [and_comm]

theorem sgnFour_comm (u v : ℤ) : sgnFour u v = sgnFour v u := by
  unfold sgnFour; simp only [and_comm]

theorem symTwo_comm (a b : ℤ) : symTwo a b = symTwo b a := by
  unfold symTwo; rw [sgnFour_comm]; ring

theorem symOdd_comm (p : ℕ) (a b : ℤ) : symOdd p a b = symOdd p b a := by
  unfold symOdd
  split_ifs with h
  · rw [mul_comm (padicValInt p a) (padicValInt p b)]; ring
  · rfl

theorem symAll_comm (S : Finset ℕ) (a b : ℤ) : symAll S a b = symAll S b a := by
  unfold symAll
  rw [symInf_comm, symTwo_comm]
  congr 1
  exact Finset.prod_congr rfl fun p _ => symOdd_comm p a b

theorem symInf_mul {a a' : ℤ} (ha : a ≠ 0) (ha' : a' ≠ 0) (b : ℤ) :
    symInf (a * a') b = symInf a b * symInf a' b := by
  unfold symInf
  by_cases hb : b < 0
  · rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne ha' with h2 | h2
    · have : ¬ a * a' < 0 := not_lt.mpr (mul_pos_of_neg_of_neg h1 h2).le
      simp [h1, h2, hb, this]
    · have : a * a' < 0 := mul_neg_of_neg_of_pos h1 h2
      simp [h1, h2.not_gt, hb, this]
    · have : a * a' < 0 := mul_neg_of_pos_of_neg h1 h2
      simp [h1.not_gt, h2, hb, this]
    · have : ¬ a * a' < 0 := not_lt.mpr (mul_pos h1 h2).le
      simp [h1.not_gt, h2.not_gt, hb, this]
  · simp [hb]

theorem mod_four_of_odd {u : ℤ} (hu : ¬ (2 : ℤ) ∣ u) : u % 4 = 1 ∨ u % 4 = 3 := by omega

theorem sgnFour_mul {u u' : ℤ} (hu : ¬ (2 : ℤ) ∣ u) (hu' : ¬ (2 : ℤ) ∣ u') (v : ℤ) :
    sgnFour (u * u') v = sgnFour u v * sgnFour u' v := by
  have hm : (u * u') % 4 = ((u % 4) * (u' % 4)) % 4 := Int.mul_emod u u' 4
  unfold sgnFour
  rcases mod_four_of_odd hu with h1 | h1 <;> rcases mod_four_of_odd hu' with h2 | h2 <;>
    by_cases hv : v % 4 = 3 <;> simp [hm, h1, h2, hv]

theorem symTwo_mul {a a' : ℤ} (ha : a ≠ 0) (ha' : a' ≠ 0) {b : ℤ} :
    symTwo (a * a') b = symTwo a b * symTwo a' b := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold symTwo
  rw [unitPart_mul ha ha', padicValInt.mul ha ha', sgnFour_mul (by exact_mod_cast unitPart_not_dvd ha)
    (by exact_mod_cast unitPart_not_dvd ha'), Int.cast_mul, map_mul, pow_add]
  rw [mul_pow]
  ring

theorem symOdd_mul (p : ℕ) {a a' : ℤ} (ha : a ≠ 0) (ha' : a' ≠ 0) (b : ℤ) :
    symOdd p (a * a') b = symOdd p a b * symOdd p a' b := by
  unfold symOdd
  split_ifs with h
  · have := Fact.mk h
    rw [unitPart_mul ha ha', padicValInt.mul ha ha', legendreSym.mul, add_mul, add_mul, pow_add, pow_add, mul_pow]
    ring
  · ring

theorem symAll_mul (S : Finset ℕ) {a a' : ℤ} (ha : a ≠ 0) (ha' : a' ≠ 0) (b : ℤ) :
    symAll S (a * a') b = symAll S a b * symAll S a' b := by
  unfold symAll
  rw [symInf_mul ha ha', symTwo_mul ha ha', Finset.prod_congr rfl fun p _ => symOdd_mul p ha ha' b,
    Finset.prod_mul_distrib]
  ring

/-! ## 4. The values at the generators -/

section Values

theorem not_dvd_one_of_prime {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 := by
  intro h
  have := Int.eq_one_of_dvd_one (by positivity) h
  have := hp.one_lt
  omega

theorem not_dvd_neg_one_of_prime {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ -1 := by
  rw [Int.dvd_neg]; exact not_dvd_one_of_prime hp

theorem not_dvd_prime_of_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) : ¬ (p : ℤ) ∣ q := by
  rw [Int.natCast_dvd_natCast]
  intro h
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

/-- [proved-standard] At a prime that divides neither number the symbol is one. -/
theorem symOdd_eq_one {p : ℕ} {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) : symOdd p a b = 1 := by
  unfold symOdd
  split_ifs with h
  · have := Fact.mk h
    rw [padicValInt.eq_zero_of_not_dvd ha, padicValInt.eq_zero_of_not_dvd hb]
    simp
  · rfl

theorem padicValInt_two_two : padicValInt 2 2 = 1 := padicValInt.self (by norm_num)

theorem unitPart_two_two : unitPart 2 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact_mod_cast unitPart_self (p := 2)

theorem two_not_dvd_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : ¬ ((2 : ℕ) : ℤ) ∣ q :=
  not_dvd_prime_of_ne Nat.prime_two hq (Ne.symm hq2)

theorem two_not_dvd_neg_one : ¬ ((2 : ℕ) : ℤ) ∣ -1 := not_dvd_neg_one_of_prime Nat.prime_two

theorem two_not_dvd_one : ¬ ((2 : ℕ) : ℤ) ∣ 1 := not_dvd_one_of_prime Nat.prime_two

theorem χ₈_sq_of_odd {q : ℕ} (hq : q % 2 = 1) : χ₈ (q : ZMod 8) * χ₈ (q : ZMod 8) = 1 := by
  rw [χ₈_nat_eq_if_mod_eight]
  split_ifs <;> omega

theorem χ₈_neg_one : χ₈ ((-1 : ℤ) : ZMod 8) = 1 := by
  rw [χ₈_int_eq_if_mod_eight]; decide

theorem odd_of_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : q % 2 = 1 :=
  Nat.odd_iff.mp (hq.eq_two_or_odd'.resolve_left hq2)

end Values

/-! ## 5. The product over every place is one -/

/-- [definition] `S` holds only odd primes. -/
def OddPrimes (S : Finset ℕ) : Prop := ∀ p ∈ S, p.Prime ∧ p ≠ 2

/-- [definition] `S` holds every odd prime that divides `a·b`. -/
def Covers (S : Finset ℕ) (a b : ℤ) : Prop := ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ a * b → p ∈ S

/-- [definition] The product of the symbols over every place is one, for every such `S`. -/
def Reciprocal (a b : ℤ) : Prop := ∀ S, OddPrimes S → Covers S a b → symAll S a b = 1

theorem Reciprocal.comm {a b : ℤ} (h : Reciprocal a b) : Reciprocal b a := by
  intro S hS hc
  rw [symAll_comm]
  exact h S hS fun p hp hp2 hd => hc p hp hp2 (by rwa [mul_comm])

theorem Reciprocal.mul_left {a a' b : ℤ} (ha : a ≠ 0) (ha' : a' ≠ 0) (h : Reciprocal a b)
    (h' : Reciprocal a' b) : Reciprocal (a * a') b := by
  intro S hS hc
  rw [symAll_mul S ha ha', h S hS (fun p hp hp2 hd => hc p hp hp2 (hd.trans ⟨a', by ring⟩)),
    h' S hS (fun p hp hp2 hd => hc p hp hp2 (hd.trans ⟨a, by ring⟩)), one_mul]

theorem reciprocal_one (b : ℤ) : Reciprocal 1 b := by
  intro S hS _
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold symAll symInf symTwo
  rw [unitPart_of_not_dvd two_not_dvd_one, padicValInt.eq_zero_of_not_dvd two_not_dvd_one,
    Finset.prod_eq_one fun p hp => ?_]
  · simp [sgnFour]
  · unfold symOdd
    split_ifs with h
    · have := Fact.mk h
      rw [unitPart_of_not_dvd (not_dvd_one_of_prime h), padicValInt.eq_zero_of_not_dvd (not_dvd_one_of_prime h)]
      simp [legendreSym.at_one]
    · rfl

/-- [definition] The generators: `−1`, `2` and the odd primes. -/
def IsGen (g : ℤ) : Prop := g = -1 ∨ g = 2 ∨ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ g = p

/-- An odd prime of `S`, or any member, divides neither `−1` nor `2`. -/
theorem prod_eq_one_of_units {S : Finset ℕ} (hS : OddPrimes S) {a b : ℤ} (ha : a = -1 ∨ a = 2) (hb : b = -1 ∨ b = 2) :
    ∏ p ∈ S, symOdd p a b = 1 := by
  refine Finset.prod_eq_one fun p hp => ?_
  obtain ⟨hpp, hp2⟩ := hS p hp
  have h1 : ¬ (p : ℤ) ∣ -1 := not_dvd_neg_one_of_prime hpp
  have h2 : ¬ (p : ℤ) ∣ 2 := by exact_mod_cast not_dvd_prime_of_ne hpp Nat.prime_two hp2
  refine symOdd_eq_one ?_ ?_
  · rcases ha with rfl | rfl <;> assumption
  · rcases hb with rfl | rfl <;> assumption

section Generators

theorem symOdd_self_right {p : ℕ} [hp : Fact p.Prime] {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    symOdd p a p = legendreSym p a := by
  unfold symOdd
  rw [dif_pos hp.out, padicValInt.eq_zero_of_not_dvd ha, unitPart_of_not_dvd ha, unitPart_self,
    padicValInt.self hp.out.one_lt]
  simp

theorem symOdd_self_left {p : ℕ} [Fact p.Prime] {b : ℤ} (hb : ¬ (p : ℤ) ∣ b) :
    symOdd p p b = legendreSym p b := by
  rw [symOdd_comm, symOdd_self_right hb]

theorem symOdd_self_self {p : ℕ} [hp : Fact p.Prime] : symOdd p p p = (-1) ^ (p / 2) := by
  unfold symOdd
  rw [dif_pos hp.out, unitPart_self, padicValInt.self hp.out.one_lt]
  simp [legendreSym.at_one]

theorem neg_one_pow_half_of_mod_four {p : ℕ} (hp : p % 2 = 1) :
    ((-1 : ℤ) ^ (p / 2) = if p % 4 = 3 then -1 else 1) := by
  split_ifs with h
  · exact Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
  · exact Even.neg_one_pow (Nat.even_iff.mpr (by omega))

theorem natCast_mod_four (p : ℕ) : ((p : ℤ) % 4 = 3) ↔ p % 4 = 3 := by omega

theorem reciprocal_neg_one_neg_one : Reciprocal (-1) (-1) := by
  intro S hS _
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold symAll
  rw [prod_eq_one_of_units hS (Or.inl rfl) (Or.inl rfl)]
  unfold symInf symTwo
  rw [unitPart_of_not_dvd two_not_dvd_neg_one, padicValInt.eq_zero_of_not_dvd two_not_dvd_neg_one]
  simp [sgnFour]

theorem reciprocal_neg_one_two : Reciprocal (-1) 2 := by
  intro S hS _
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold symAll
  rw [prod_eq_one_of_units hS (Or.inl rfl) (Or.inr rfl)]
  unfold symInf symTwo
  rw [unitPart_of_not_dvd two_not_dvd_neg_one, padicValInt.eq_zero_of_not_dvd two_not_dvd_neg_one, unitPart_two_two,
    padicValInt_two_two, χ₈_neg_one]
  simp [sgnFour]

theorem reciprocal_two_two : Reciprocal 2 2 := by
  intro S hS _
  unfold symAll
  rw [prod_eq_one_of_units hS (Or.inr rfl) (Or.inr rfl)]
  unfold symInf symTwo
  rw [unitPart_two_two, padicValInt_two_two]
  simp [sgnFour]

/-- With `q ∈ S` an odd prime, the product over `S` of the symbols of `a` and `q` is the one at `q`, when no other member of
`S` divides `a`. -/
theorem prod_eq_single_prime {S : Finset ℕ} (hS : OddPrimes S) {q : ℕ} (hq : q.Prime) (hqS : q ∈ S) {a : ℤ}
    (ha : ∀ p ∈ S, p ≠ q → ¬ (p : ℤ) ∣ a) : ∏ p ∈ S, symOdd p a q = symOdd q a q :=
  Finset.prod_eq_single q (fun p hp hpq => symOdd_eq_one (ha p hp hpq) (not_dvd_prime_of_ne (hS p hp).1 hq hpq))
    (fun h => absurd hqS h)

theorem reciprocal_neg_one_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : Reciprocal (-1) q := by
  intro S hS hc
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := Fact.mk hq
  have hqS : q ∈ S := hc q hq hq2 ⟨-1, by ring⟩
  unfold symAll
  rw [prod_eq_single_prime hS hq hqS (fun p hp _ => not_dvd_neg_one_of_prime (hS p hp).1),
    symOdd_self_right (not_dvd_neg_one_of_prime hq), legendreSym.at_neg_one hq2]
  unfold symInf symTwo
  rw [unitPart_of_not_dvd two_not_dvd_neg_one, padicValInt.eq_zero_of_not_dvd two_not_dvd_neg_one,
    unitPart_of_not_dvd (two_not_dvd_prime hq hq2), padicValInt.eq_zero_of_not_dvd (two_not_dvd_prime hq hq2),
    χ₄_nat_eq_if_mod_four]
  have hodd := odd_of_prime hq hq2
  have hq0 : ¬ (q : ℤ) < 0 := by omega
  rcases (by omega : q % 4 = 1 ∨ q % 4 = 3) with h | h
  · have h' : ¬ (q : ℤ) % 4 = 3 := by omega
    simp [sgnFour, hq0, h', h, hodd]
  · have h' : (q : ℤ) % 4 = 3 := by omega
    simp [sgnFour, hq0, h', h, hodd]

theorem reciprocal_two_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : Reciprocal 2 q := by
  intro S hS hc
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := Fact.mk hq
  have hqS : q ∈ S := hc q hq hq2 ⟨2, by ring⟩
  have h2q : ¬ (q : ℤ) ∣ 2 := by exact_mod_cast not_dvd_prime_of_ne hq Nat.prime_two hq2
  unfold symAll
  have hS2 : ∀ p ∈ S, p ≠ q → ¬ (p : ℤ) ∣ 2 := fun p hp _ => by
    exact_mod_cast not_dvd_prime_of_ne (hS p hp).1 Nat.prime_two (hS p hp).2
  rw [prod_eq_single_prime hS hq hqS hS2, symOdd_self_right h2q, legendreSym.at_two hq2]
  unfold symTwo
  rw [unitPart_two_two, padicValInt_two_two, unitPart_of_not_dvd (two_not_dvd_prime hq hq2),
    padicValInt.eq_zero_of_not_dvd (two_not_dvd_prime hq hq2)]
  have hsq := χ₈_sq_of_odd (odd_of_prime hq hq2)
  have hInf : symInf 2 q = 1 := by simp [symInf]
  have hs : sgnFour 1 q = 1 := by simp [sgnFour]
  simp only [hInf, hs, pow_one, pow_zero, mul_one, one_mul, Int.cast_natCast]
  exact hsq

theorem reciprocal_prime_self {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : Reciprocal p p := by
  intro S hS hc
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := Fact.mk hp
  have hpS : p ∈ S := hc p hp hp2 ⟨p, by ring⟩
  unfold symAll
  rw [prod_eq_single_prime hS hp hpS (fun r hr hrp => not_dvd_prime_of_ne (hS r hr).1 hp hrp), symOdd_self_self,
    neg_one_pow_half_of_mod_four (odd_of_prime hp hp2)]
  unfold symInf symTwo
  rw [unitPart_of_not_dvd (two_not_dvd_prime hp hp2), padicValInt.eq_zero_of_not_dvd (two_not_dvd_prime hp hp2)]
  have hp0 : ¬ (p : ℤ) < 0 := by omega
  have hodd := odd_of_prime hp hp2
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h
  · have h' : ¬ (p : ℤ) % 4 = 3 := by omega
    simp [sgnFour, hp0, h', h]
  · have h' : (p : ℤ) % 4 = 3 := by omega
    simp [sgnFour, hp0, h', h]

/-- [proved-standard] For two distinct odd primes the product over every place is quadratic reciprocity. -/
theorem reciprocal_prime_prime {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    Reciprocal p q := by
  intro S hS hc
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := Fact.mk hp
  have := Fact.mk hq
  have hpS : p ∈ S := hc p hp hp2 ⟨q, rfl⟩
  have hqS : q ∈ S := hc q hq hq2 ⟨p, by ring⟩
  unfold symAll
  rw [Finset.prod_eq_mul p q hpq (fun r hr hr' => symOdd_eq_one (not_dvd_prime_of_ne (hS r hr).1 hp hr'.1)
    (not_dvd_prime_of_ne (hS r hr).1 hq hr'.2)) (fun h => absurd hpS h) (fun h => absurd hqS h),
    symOdd_self_left (not_dvd_prime_of_ne hp hq hpq), symOdd_self_right (not_dvd_prime_of_ne hq hp (Ne.symm hpq))]
  have hqr := legendreSym.quadratic_reciprocity hp2 hq2 hpq
  unfold symInf symTwo
  rw [unitPart_of_not_dvd (two_not_dvd_prime hp hp2), padicValInt.eq_zero_of_not_dvd (two_not_dvd_prime hp hp2),
    unitPart_of_not_dvd (two_not_dvd_prime hq hq2), padicValInt.eq_zero_of_not_dvd (two_not_dvd_prime hq hq2)]
  have hp0 : ¬ (p : ℤ) < 0 := by omega
  have hpo := odd_of_prime hp hp2
  have hqo := odd_of_prime hq hq2
  have hsign : ((-1 : ℤ) ^ (p / 2 * (q / 2)) = if p % 4 = 3 ∧ q % 4 = 3 then -1 else 1) := by
    split_ifs with h
    · exact Odd.neg_one_pow (Nat.odd_mul.mpr ⟨Nat.odd_iff.mpr (by omega), Nat.odd_iff.mpr (by omega)⟩)
    · refine Even.neg_one_pow ?_
      rcases (by omega : p % 4 = 1 ∨ q % 4 = 1) with h1 | h1
      · exact (Nat.even_iff.mpr (by omega)).mul_right _
      · exact (Nat.even_iff.mpr (by omega)).mul_left _
  rw [hsign] at hqr
  have hm : ∀ x y : ℤ, x * y = 1 → y * x = 1 := fun x y h => by rw [mul_comm]; exact h
  simp only [sgnFour, hp0, false_and, if_false, natCast_mod_four, one_mul, pow_zero, mul_one]
  split_ifs at hqr ⊢ with h
  · linear_combination (-1 : ℤ) * hqr
  · linear_combination hqr

theorem reciprocal_gen {g h : ℤ} (hg : IsGen g) (hh : IsGen h) : Reciprocal g h := by
  rcases hg with rfl | rfl | ⟨p, hp, hp2, rfl⟩ <;> rcases hh with rfl | rfl | ⟨q, hq, hq2, rfl⟩
  · exact reciprocal_neg_one_neg_one
  · exact reciprocal_neg_one_two
  · exact reciprocal_neg_one_prime hq hq2
  · exact reciprocal_neg_one_two.comm
  · exact reciprocal_two_two
  · exact reciprocal_two_prime hq hq2
  · exact (reciprocal_neg_one_prime hp hp2).comm
  · exact (reciprocal_two_prime hp hp2).comm
  · by_cases hpq : p = q
    · subst hpq; exact reciprocal_prime_self hp hp2
    · exact reciprocal_prime_prime hp hp2 hq hq2 hpq

end Generators

/-- [proved-standard] If the product over every place is one for `a` against each generator, it is one for `a` against every
nonzero whole number. -/
theorem reciprocal_of_gens {a : ℤ} (h1 : Reciprocal a 1) (hgen : ∀ g, IsGen g → Reciprocal a g) :
    ∀ b : ℤ, b ≠ 0 → Reciprocal a b := by
  have hnat : ∀ n : ℕ, n ≠ 0 → Reciprocal a n := by
    intro n
    induction n using Nat.recOnMul with
    | zero => intro h; exact absurd rfl h
    | one => intro _; exact_mod_cast h1
    | prime p hp =>
      intro _
      by_cases hp2 : p = 2
      · subst hp2; exact_mod_cast hgen 2 (Or.inr (Or.inl rfl))
      · exact hgen p (Or.inr (Or.inr ⟨p, hp, hp2, rfl⟩))
    | mul m n ihm ihn =>
      intro hmn
      have hm : m ≠ 0 := fun h => hmn (by simp [h])
      have hn : n ≠ 0 := fun h => hmn (by simp [h])
      push_cast
      exact ((ihm hm).comm.mul_left (by exact_mod_cast hm) (by exact_mod_cast hn) (ihn hn).comm).comm
  intro b hb
  rcases Int.natAbs_eq b with hb' | hb'
  · rw [hb']; exact hnat _ (by omega)
  · rw [hb', neg_eq_neg_one_mul]
    have hn : (b.natAbs : ℤ) ≠ 0 := by omega
    exact ((hgen (-1) (Or.inl rfl)).comm.mul_left (by norm_num) hn (hnat _ (by omega)).comm).comm

/-- [proved-standard] **Hilbert's reciprocity over the rationals, for whole numbers:** for nonzero `a` and `b`, the product of
the symbols at the real place, at the place two and at every odd prime is one. No sign is global: the odd places leave a sign
over, and the place two carries it. -/
theorem product_formula {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : Reciprocal a b := by
  have hgen : ∀ g, IsGen g → ∀ b : ℤ, b ≠ 0 → Reciprocal g b := by
    intro g hg
    exact reciprocal_of_gens (reciprocal_one g).comm (fun h hh => reciprocal_gen hg hh)
  exact (reciprocal_of_gens (reciprocal_one b).comm (fun g hg => (hgen g hg b hb).comm) a ha).comm

/-- [proved-standard] **The sign the odd place leaves, the place two carries:** for `−1` and `3` the symbol is `−1` at the
prime three (`−1` is not a square on the ring of three) and `−1` at the place two, and one at the real place. -/
theorem neg_one_three : symOdd 3 (-1) 3 = -1 ∧ symTwo (-1) 3 = -1 ∧ symInf (-1) 3 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, ?_, by simp [symInf]⟩
  · have h := symOdd_self_right (p := 3) (not_dvd_neg_one_of_prime Nat.prime_three)
    rw [legendreSym.at_neg_one (by norm_num)] at h
    simp only [Nat.cast_ofNat] at h
    rw [h]
    rfl
  · have h3 : ¬ ((2 : ℕ) : ℤ) ∣ 3 := by norm_num
    unfold symTwo
    rw [unitPart_of_not_dvd two_not_dvd_neg_one, padicValInt.eq_zero_of_not_dvd two_not_dvd_neg_one,
      unitPart_of_not_dvd h3, padicValInt.eq_zero_of_not_dvd h3]
    simp [sgnFour]

/-- [definition] The odd primes that divide `a·b`. -/
def oddPrimesOf (a b : ℤ) : Finset ℕ := (a * b).natAbs.primeFactors.filter (· ≠ 2)

/-- [proved-standard] The product over every place, with the odd places those that divide `a·b`, is one. -/
theorem product_formula' {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : symAll (oddPrimesOf a b) a b = 1 := by
  refine product_formula ha hb _ (fun p hp => ?_) (fun p hp hp2 hd => ?_)
  · simp only [oddPrimesOf, Finset.mem_filter, Nat.mem_primeFactors] at hp
    exact ⟨hp.1.1, hp.2⟩
  · simp only [oddPrimesOf, Finset.mem_filter, Nat.mem_primeFactors]
    refine ⟨⟨hp, Int.natCast_dvd.mp hd, ?_⟩, hp2⟩
    simpa using mul_ne_zero ha hb


/-! ## 6. The symbol is solvability at an odd prime -/

section Solvability

open Polynomial PadicInt

variable {p : ℕ} [hp : Fact p.Prime]

theorem toZMod_eq_zero_iff (z : ℤ_[p]) : toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits]

theorem norm_eq_one_of_toZMod_ne_zero {z : ℤ_[p]} (h : toZMod z ≠ 0) : ‖z‖ = 1 := by
  rcases (norm_le_one z).lt_or_eq with hlt | heq
  · exact absurd ((toZMod_eq_zero_iff z).mpr hlt) h
  · exact heq

theorem toZMod_lift (x0 : ZMod p) : toZMod (x0.val : ℤ_[p]) = x0 := by
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem two_ne_zero_zmod (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 :=
  Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp2)

/-- [proved-standard] **Hensel's step for a square:** a point of `a·x² + c = 0` on the ring of `p` with `2·a·x₀ ≠ 0` lifts to a
root in the `p`-adic integers. -/
theorem lift_root {a c : ℤ_[p]} {x0 : ZMod p} (h0 : toZMod a * x0 ^ 2 + toZMod c = 0)
    (hd : (2 : ZMod p) * toZMod a * x0 ≠ 0) : ∃ x : ℤ_[p], a * x ^ 2 + c = 0 := by
  set F : ℤ_[p][X] := C a * X ^ 2 + C c with hF
  set x : ℤ_[p] := (x0.val : ℤ_[p])
  have hFx : F.aeval x = a * x ^ 2 + c := by simp [hF]
  have hF'x : F.derivative.aeval x = 2 * a * x := by
    simp [hF, derivative_mul]
    ring
  have h1 : ‖F.aeval x‖ < 1 := by
    rw [← toZMod_eq_zero_iff, hFx, map_add, map_mul, map_pow, toZMod_lift]
    exact h0
  have h2 : ‖F.derivative.aeval x‖ = 1 := by
    refine norm_eq_one_of_toZMod_ne_zero ?_
    rw [hF'x, map_mul, map_mul, toZMod_lift, map_ofNat]
    exact hd
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := F) (a := x) (by rw [h2]; simpa using h1)
  refine ⟨z, ?_⟩
  simpa [hF] using hz

/-- [proved-standard] A point of `a·x² + b·y² = 1` on the ring of `p` lifts to the `p`-adic integers. -/
theorem lift_conic_point (hp2 : p ≠ 2) {a b : ℤ_[p]} (ha : toZMod a ≠ 0) (hb : toZMod b ≠ 0) {x0 y0 : ZMod p}
    (h : toZMod a * x0 ^ 2 + toZMod b * y0 ^ 2 = 1) : ∃ x y : ℤ_[p], a * x ^ 2 + b * y ^ 2 = 1 := by
  by_cases hx0 : x0 = 0
  · have hy0 : y0 ≠ 0 := by
      rintro rfl
      simp [hx0] at h
    obtain ⟨y, hy⟩ := lift_root (a := b) (c := a * (0 : ℤ_[p]) ^ 2 - 1) (x0 := y0)
      (by rw [map_sub, map_mul, map_pow, map_zero, map_one]; rw [hx0] at h; linear_combination h)
      (mul_ne_zero (mul_ne_zero (two_ne_zero_zmod hp2) hb) hy0)
    exact ⟨0, y, by linear_combination hy⟩
  · obtain ⟨x, hx⟩ := lift_root (a := a) (c := b * ((y0.val : ℕ) : ℤ_[p]) ^ 2 - 1) (x0 := x0)
      (by rw [map_sub, map_mul, map_pow, toZMod_lift, map_one]; linear_combination h)
      (mul_ne_zero (mul_ne_zero (two_ne_zero_zmod hp2) ha) hx0)
    exact ⟨x, ((y0.val : ℕ) : ℤ_[p]), by linear_combination hx⟩

/-- [proved-standard] With one coefficient carrying `p` once, `p·u·x² + v·y² = z²` has a primitive `p`-adic point exactly when
`v` is a square on the ring of `p`. -/
theorem point_iff_square (hp2 : p ≠ 2) {u v : ℤ_[p]} (hu : toZMod u ≠ 0) (hv : toZMod v ≠ 0) :
    (∃ x y z : ℤ_[p], (toZMod x ≠ 0 ∨ toZMod y ≠ 0 ∨ toZMod z ≠ 0) ∧ p * u * x ^ 2 + v * y ^ 2 = z ^ 2) ↔
      IsSquare (toZMod v) := by
  constructor
  · rintro ⟨x, y, z, hprim, heq⟩
    have hmod : toZMod v * toZMod y ^ 2 = toZMod z ^ 2 := by
      have := congrArg toZMod heq
      simp only [map_add, map_mul, map_pow, map_natCast, ZMod.natCast_self, zero_mul] at this
      linear_combination this
    by_cases hy : toZMod y = 0
    · exfalso
      have hz : toZMod z = 0 := by
        rw [hy] at hmod
        exact pow_eq_zero_iff (two_ne_zero) |>.mp (by rw [← hmod]; ring)
      obtain ⟨y1, rfl⟩ := (norm_lt_one_iff_dvd y).mp ((toZMod_eq_zero_iff y).mp hy)
      obtain ⟨z1, rfl⟩ := (norm_lt_one_iff_dvd z).mp ((toZMod_eq_zero_iff z).mp hz)
      have hpne : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      have h2 : u * x ^ 2 = p * (z1 ^ 2 - v * y1 ^ 2) := by
        apply mul_left_cancel₀ hpne
        linear_combination heq
      have hx : toZMod x = 0 := by
        have := congrArg toZMod h2
        simp only [map_mul, map_pow, map_natCast, ZMod.natCast_self, zero_mul] at this
        exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp this).resolve_left hu)
      rcases hprim with h | h | h
      · exact h hx
      · exact h hy
      · exact h hz
    · refine ⟨toZMod z / toZMod y, ?_⟩
      field_simp
      linear_combination hmod
  · rintro ⟨s, hs⟩
    have hs0 : s ≠ 0 := by rintro rfl; exact hv (by simpa using hs)
    obtain ⟨z, hz⟩ := lift_root (a := 1) (c := -v) (x0 := s) (by rw [map_one, map_neg, hs]; ring)
      (by rw [map_one, mul_one]; exact mul_ne_zero (two_ne_zero_zmod hp2) hs0)
    exact ⟨0, 1, z, Or.inr (Or.inl (by simp)), by linear_combination -hz⟩

theorem intCast_ne_zero_of_not_dvd {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) : ((u : ZMod p)) ≠ 0 := by
  rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- [proved-standard] **At an odd prime dividing neither coefficient, the symbol is one and the conic has a point**:
`u·x² + v·y² = 1` is solved in the `p`-adic integers. -/
theorem symOdd_unit_point (hp2 : p ≠ 2) {u v : ℤ} (hu : ¬ (p : ℤ) ∣ u) (hv : ¬ (p : ℤ) ∣ v) :
    symOdd p u v = 1 ∧ ∃ x y : ℤ_[p], (u : ℤ_[p]) * x ^ 2 + (v : ℤ_[p]) * y ^ 2 = 1 := by
  refine ⟨symOdd_eq_one hu hv, ?_⟩
  have hu' : toZMod (u : ℤ_[p]) ≠ 0 := by rw [map_intCast]; exact intCast_ne_zero_of_not_dvd hu
  have hv' : toZMod (v : ℤ_[p]) ≠ 0 := by rw [map_intCast]; exact intCast_ne_zero_of_not_dvd hv
  obtain ⟨x0, y0, h⟩ := Holonics.EllipticCurve.ConicPlaces.conic_point_at_good_prime hp2 hu' hv'
  exact lift_conic_point hp2 hu' hv' h

/-- [proved-standard] **With `p` once in one coefficient, the symbol is one exactly when the conic has a point**: for `u` and
`v` prime to the odd prime `p`, `(p·u, v)_p = 1` exactly when `p·u·x² + v·y² = z²` has a primitive `p`-adic point. -/
theorem symOdd_once_iff (hp2 : p ≠ 2) {u v : ℤ} (hu : ¬ (p : ℤ) ∣ u) (hv : ¬ (p : ℤ) ∣ v) :
    symOdd p (p * u) v = 1 ↔ ∃ x y z : ℤ_[p], (toZMod x ≠ 0 ∨ toZMod y ≠ 0 ∨ toZMod z ≠ 0) ∧
      ((p * u : ℤ) : ℤ_[p]) * x ^ 2 + (v : ℤ_[p]) * y ^ 2 = z ^ 2 := by
  have hu0 : u ≠ 0 := by rintro rfl; exact hu (dvd_zero _)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hsym : symOdd p (p * u) v = legendreSym p v := by
    unfold symOdd
    rw [dif_pos hp.out, unitPart_mul hp0 hu0, unitPart_self, unitPart_of_not_dvd hu, unitPart_of_not_dvd hv,
      padicValInt.eq_zero_of_not_dvd hv, padicValInt.mul hp0 hu0, padicValInt.self hp.out.one_lt,
      padicValInt.eq_zero_of_not_dvd hu]
    simp
  have hu' : toZMod (u : ℤ_[p]) ≠ 0 := by rw [map_intCast]; exact intCast_ne_zero_of_not_dvd hu
  have hv' : toZMod (v : ℤ_[p]) ≠ 0 := by rw [map_intCast]; exact intCast_ne_zero_of_not_dvd hv
  rw [hsym, legendreSym.eq_one_iff p (intCast_ne_zero_of_not_dvd hv)]
  have key := point_iff_square hp2 hu' hv'
  rw [map_intCast] at key
  rw [← key]
  push_cast
  rfl

end Solvability

end Holonics.EllipticCurve.PlaceSymbols
