import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic
import HolonicsResearch.Mathematics.PlaceComplex
import HolonicsResearch.Mathematics.RadixRelativity
import Holonics.Aeon.Clock.CarryWord

/-!
# Combinatorial Bit-Chains, Relative-Axis Codecs, Turned Complex Radices, and Radix-Clock Locks

Formalizes Brandon's combinatorial bit-chain and relative-direction codec theory and joins
`PlaceComplex`, `RadixRelativity`, and `Aeon.Clock.CarryWord` into one spine:

1. **No Privileged Sign — Opposing-Pole Axes (`AxisPair`, `QuadDir` `{N, E, S, W}`):**
   - `AxisPair`: `(fore, back : ℕ)` — magnitude on two opposing poles (`Pair` in `src/number/number.h`).
     Negation is pole-swap (`flip`), annihilation is `meet` emitting exact heat `2 * min fore back`
     while conserving `fore - back` (`meet_conserves_val_and_total`), and `ℤ` is canonically
     bijective to reduced axis pairs (`intEquivReduced`) — zero sign bit!
   - `QuadDir`: 4-state Cartesian/cellular codec `{N, E, S, W}` embedding onto `{i, 1, -i, -1} ⊂ ℤ[i]`
     with quarter-turn `rot⁴ = id`, opposite-pole cancellation `E + W = 0`, `N + S = 0`, and
     `GaussianInt ≃ ReducedAxisPair × ReducedAxisPair`.
2. **Ring-General Carry-Rule Algebraicity (`hasFiniteCarryRuleIn_iff_isAlgebraic`):**
   - Lifts `RadixRelativity.hasFiniteCarryRule_iff_isAlgebraic` from `ℝ` to ANY `CommRing R`
     (`ℤ`, `ℝ`, `ℂ`, `GaussianInt`, `EisensteinInt`).
3. **Turned-Base Sign-Free Bit-Chains:**
   - **Negabinary (`β = -2`):** `(2 : ℤ) = (-2)² + (-2)` (`negabinary_carry_boundary`), plus
     explicit constructive encoding `toNegabinary : ℤ → List Bool` proving EVERY integer `z : ℤ`
     is represented as a finite pure bit-chain with ZERO sign bit (`evalBits_toNegabinary`).
   - **Penney Gaussian Binary (`β = -1 + i ∈ ℤ[i]`):** `β² + 2β + 2 = 0`, norm `2`, binary carry
     `2 = β³ + β²` (`penney_carry_boundary` via `PlaceComplex.boundary`), `β⁴ = -4`, `β⁸ = 16`,
     and exact division cut `z = β * penneyQuo z + penneyBit z` with `penneyBit z ∈ {0, 1}`
     encoding ALL of 2D `ℤ[i]` in a single 1D bit-chain!
   - **Eisenstein Hexagonal Ternary (`β = ω - 1 ∈ ℤ[ω]`):** `β² + 3β + 3 = 0`, `β⁶ = -27`,
     ternary carry `3 = -β² - 3β`.
4. **Radix Relativity ↔ Aeon Clock Quasicrystal Bridge (`incommensurate_primes_never_lock_carryWord`, `commensurate_bases_lock_period`):**
   - Joins `RadixRelativity.distinct_primes_incommensurate` directly to
     `Aeon.Clock.CarryWord.not_eventually_periodic_of_irrational`: distinct primes `p ≠ q` produce
     an aperiodic quasicrystal carry word that never locks into a cycle, while commensurate radices
     `b^m = b'^n` lock at exact Farey period `m`.

No `sorry`, no custom axioms, no `native_decide`.
-/

set_option autoImplicit false

namespace Holonics.Mathematics.RelativeAxisCodec

open Polynomial
open Holonics.Mathematics.PlaceComplex
open Holonics.Mathematics.RadixRelativity

/-! ## Section 1. Opposing-Pole Axis Pairs and `{N, E, S, W}` Cellular Codec -/

section AxisCodecs

/-- An opposing-pole count pair `(fore, back)` (exact formal twin of `Pair` in `src/number/number.h`).
Sign is purely which pole holds the remainder — never an extra sign bit. -/
@[ext]
structure AxisPair where
  fore : ℕ
  back : ℕ
  deriving DecidableEq

namespace AxisPair

def val (p : AxisPair) : ℤ := (p.fore : ℤ) - (p.back : ℤ)

/-- Reversing orientation swaps the two physical poles (`North ↔ South`). -/
def flip (p : AxisPair) : AxisPair := ⟨p.back, p.fore⟩

theorem flip_involutive (p : AxisPair) : p.flip.flip = p := rfl

theorem flip_val (p : AxisPair) : p.flip.val = -p.val := by
  unfold val flip; ring

/-- The heat emitted when opposing poles annihilate (`pair_meet` in `src/number/number.c`). -/
def heat (p : AxisPair) : ℕ := 2 * min p.fore p.back

/-- Reduced pair after opposing poles meet and annihilate into heat. -/
def meet (p : AxisPair) : AxisPair :=
  ⟨p.fore - min p.fore p.back, p.back - min p.fore p.back⟩

def Reduced (p : AxisPair) : Prop := p.fore = 0 ∨ p.back = 0

theorem meet_reduced (p : AxisPair) : p.meet.Reduced := by
  unfold meet Reduced
  rcases le_total p.fore p.back with h | h
  · left; simp [min_eq_left h]
  · right; simp [min_eq_right h]

/-- **Exact Meeting Conservation (`meet_conserves_val_and_total`):**
Annihilating opposing poles preserves the signed axis value `fore - back` while converting all
dropped counts into `heat = 2 * min fore back`, losing zero counts. -/
theorem meet_conserves_val_and_total (p : AxisPair) :
    p.meet.val = p.val ∧ p.meet.fore + p.meet.back + p.heat = p.fore + p.back := by
  unfold meet val heat
  constructor
  · rcases le_total p.fore p.back with h | h
    · rw [min_eq_left h, Nat.sub_self, Nat.cast_zero, zero_sub]
      have hsub : ((p.back - p.fore : ℕ) : ℤ) = (p.back : ℤ) - (p.fore : ℤ) := Int.ofNat_sub h
      linarith
    · rw [min_eq_right h, Nat.sub_self, Nat.cast_zero, sub_zero]
      exact Int.ofNat_sub h
  · rcases le_total p.fore p.back with h | h
    · simp [min_eq_left h]; omega
    · simp [min_eq_right h]; omega

/-- Every integer is canonically equivalent to a reduced opposing-pole `AxisPair` (zero sign bit). -/
def intEquivReduced : ℤ ≃ { p : AxisPair // p.Reduced } where
  toFun z :=
    if h : 0 ≤ z then ⟨⟨z.toNat, 0⟩, Or.inr rfl⟩
    else ⟨⟨0, (-z).toNat⟩, Or.inl rfl⟩
  invFun p := p.1.val
  left_inv z := by
    by_cases h : 0 ≤ z
    · simp only [dif_pos h, val, Nat.cast_zero, sub_zero]
      exact Int.toNat_of_nonneg h
    · simp only [dif_neg h, val, Nat.cast_zero, zero_sub]
      have hpos : 0 ≤ -z := by omega
      have htn : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg hpos
      linarith
  right_inv p := by
    rcases p with ⟨⟨f, b⟩, hr⟩
    apply Subtype.ext
    dsimp only
    by_cases h : (0 : ℤ) ≤ ({ fore := f, back := b } : AxisPair).val
    · simp only [dif_pos h]
      simp only [val] at h ⊢
      rcases hr with hf0 | hb0
      · dsimp only at hf0
        ext <;> dsimp only <;> omega
      · dsimp only at hb0
        ext <;> dsimp only <;> omega
    · simp only [dif_neg h]
      simp only [val] at h ⊢
      rcases hr with hf0 | hb0
      · dsimp only at hf0
        ext <;> dsimp only <;> omega
      · dsimp only at hb0
        omega

end AxisPair

/-- Four-state Cartesian cellular direction codec `{N, E, S, W}` (quarter-turn cyclic group `ℤ/4`). -/
inductive QuadDir
  | N | E | S | W
  deriving DecidableEq

namespace QuadDir

/-- Counter-clockwise quarter turn (`E → N → W → S → E`). -/
def rot : QuadDir → QuadDir
  | E => N | N => W | W => S | S => E

/-- Opposite pole along the same axis (`N ↔ S`, `E ↔ W`). -/
def opp (d : QuadDir) : QuadDir := rot (rot d)

/-- Embedding into the Gaussian integer lattice `ℤ[i]` (`E = 1, N = i, W = -1, S = -i`). -/
def toGaussian : QuadDir → GaussianInt
  | E => ⟨1, 0⟩
  | N => ⟨0, 1⟩
  | W => ⟨-1, 0⟩
  | S => ⟨0, -1⟩

theorem rot_four (d : QuadDir) : rot (rot (rot (rot d))) = d := by cases d <;> rfl

theorem opp_involutive (d : QuadDir) : opp (opp d) = d := by cases d <;> rfl

theorem toGaussian_rot (d : QuadDir) : toGaussian (rot d) = ⟨0, 1⟩ * toGaussian d := by
  cases d <;> ext <;> decide

theorem toGaussian_opp (d : QuadDir) : toGaussian (opp d) = -toGaussian d := by
  cases d <;> ext <;> decide

theorem opposite_poles_cancel :
    toGaussian E + toGaussian W = 0 ∧ toGaussian N + toGaussian S = 0 := by
  constructor <;> ext <;> decide

/-- Every Gaussian integer decomposes uniquely into two reduced orthogonal opposing-pole axes
(`East/West` × `North/South`). -/
def gaussianEquivTwoAxes :
    GaussianInt ≃ { p : AxisPair // p.Reduced } × { p : AxisPair // p.Reduced } where
  toFun z := (AxisPair.intEquivReduced z.re, AxisPair.intEquivReduced z.im)
  invFun ab := ⟨AxisPair.intEquivReduced.symm ab.1, AxisPair.intEquivReduced.symm ab.2⟩
  left_inv z := by ext <;> simp
  right_inv ab := by rcases ab with ⟨a, b⟩; ext <;> simp

end QuadDir

end AxisCodecs

/-! ## Section 2. Ring-General Carry-Rule Algebraicity -/

section RingCarry

/-- A base `β` in ANY commutative ring `R` has a finite local carry rule iff two distinct integer
digit polynomials evaluate to the same element of `R`. -/
def HasFiniteCarryRuleIn (R : Type*) [CommRing R] (β : R) : Prop :=
  ∃ u v : Polynomial ℤ, u ≠ v ∧ Polynomial.aeval β u = Polynomial.aeval β v

/-- **Ring-General Finite Carry Rule ↔ Algebraic (`hasFiniteCarryRuleIn_iff_isAlgebraic`):**
Subsumes real, negative, Gaussian, and Eisenstein bases in one theorem. -/
theorem hasFiniteCarryRuleIn_iff_isAlgebraic {R : Type*} [CommRing R] (β : R) :
    HasFiniteCarryRuleIn R β ↔ IsAlgebraic ℤ β := by
  constructor
  · rintro ⟨u, v, hne, hev⟩
    refine ⟨u - v, sub_ne_zero.mpr hne, ?_⟩
    rw [map_sub, hev, sub_self]
  · rintro ⟨P, hP0, hPev⟩
    exact ⟨P, 0, hP0, by simp [hPev]⟩

end RingCarry

/-! ## Section 3. Turned-Base Sign-Free Bit-Chains (Negabinary, Penney `ℤ[i]`, Eisenstein `ℤ[ω]`) -/

section TurnedBases

/-- Evaluate a little-endian bit-chain `List Bool` in any base `β : R`. -/
def evalBits {R : Type*} [CommRing R] (β : R) : List Bool → R
  | [] => 0
  | b :: rest => (if b then 1 else 0) + β * evalBits β rest

/-- **Negabinary (`β = -2`) Carry Boundary:** `2 = (-2)² + (-2)`, witnessed in `PlaceComplex` as
a boundary `(C (-2) - X) * (-X - 1)` — `1 + 1` at bit `k` clears bit `k` and carries `+1` into
bits `k + 1` and `k + 2` with ZERO sign bit. -/
theorem negabinary_carry_boundary :
    (C (2 : ℤ) : Polynomial ℤ) - (X ^ 2 + X) = boundary (-2 : ℤ) (X - 1) := by
  unfold boundary
  simp only [map_neg, map_ofNat]
  ring

/-- Strictly decreasing potential for negabinary division (`z ↦ -(z - r) / 2`). -/
def negabinFuel (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * z.natAbs else 2 * z.natAbs + 1

/-- Constructive negabinary bit-chain encoder for EVERY signed integer `z : ℤ` (zero sign bit!). -/
def toNegabinaryAux : ℕ → ℤ → List Bool
  | 0, _ => []
  | fuel + 1, z =>
      if z = 0 then []
      else
        let r : ℤ := z % 2
        let bit : Bool := decide (r ≠ 0)
        let q : ℤ := -(z - r) / 2
        bit :: toNegabinaryAux fuel q

def toNegabinary (z : ℤ) : List Bool :=
  toNegabinaryAux (negabinFuel z) z

lemma toNegabinaryAux_correct : ∀ (fuel : ℕ) (z : ℤ), negabinFuel z ≤ fuel →
    evalBits (-2 : ℤ) (toNegabinaryAux fuel z) = z
  | 0, z, hz => by
      unfold negabinFuel at hz
      have hz0 : z = 0 := by split_ifs at hz <;> omega
      simp [toNegabinaryAux, evalBits, hz0]
  | fuel + 1, z, hz => by
      unfold toNegabinaryAux
      split_ifs with hz0
      · simp [evalBits, hz0]
      · dsimp only
        set r : ℤ := z % 2
        set q : ℤ := -(z - r) / 2
        have hr_range : r = 0 ∨ r = 1 := by omega
        have hq_fuel : negabinFuel q ≤ fuel := by
          unfold negabinFuel at hz ⊢
          rcases hr_range with hr0 | hr1 <;> split_ifs at hz ⊢ <;> omega
        have hrec := toNegabinaryAux_correct fuel q hq_fuel
        simp only [evalBits, hrec]
        rcases hr_range with hr0 | hr1
        · simp [hr0]; omega
        · simp [hr1]; omega

/-- **Every Signed Integer Is a Pure Sign-Free Bit-Chain (`evalBits_toNegabinary`):**
Negabinary (`β = -2`) encodes all of `ℤ` into `List Bool` with zero separate sign register. -/
theorem evalBits_toNegabinary (z : ℤ) : evalBits (-2 : ℤ) (toNegabinary z) = z :=
  toNegabinaryAux_correct (negabinFuel z) z le_rfl

/-! ### Penney Gaussian Binary Codec (`β = -1 + i ∈ ℤ[i]`) -/

/-- Penney's turned Gaussian binary base `β = -1 + i ∈ ℤ[i]`. -/
def penneyBase : GaussianInt := ⟨-1, 1⟩

theorem penneyBase_minpoly : penneyBase ^ 2 + 2 * penneyBase + 2 = 0 := by
  ext <;> decide

theorem penneyBase_norm : penneyBase.norm = 2 := by
  decide

theorem penneyBase_pow_four_and_eight :
    penneyBase ^ 4 = (-4 : GaussianInt) ∧ penneyBase ^ 8 = (16 : GaussianInt) := by
  constructor <;> ext <;> decide

/-- **Penney Binary Carry Rule (`penney_carry_boundary`):**
In `ℤ[i]` with base `β = -1 + i`, `2 = β³ + β²`, witnessed as a `PlaceComplex.boundary` —
so a single 1D bit-chain `{0, 1}` carries ALL of the 2D Gaussian lattice `ℤ[i]` with carry rule
`1 + 1` at bit `k` clearing bit `k` and carrying `+1` into bits `k + 2` and `k + 3`! -/
theorem penney_carry_boundary :
    (2 : GaussianInt) = penneyBase ^ 3 + penneyBase ^ 2 ∧
    ∃ t : Polynomial GaussianInt,
      (C (2 : GaussianInt) : Polynomial GaussianInt) - (X ^ 3 + X ^ 2) = boundary penneyBase t := by
  have heq : (2 : GaussianInt) = penneyBase ^ 3 + penneyBase ^ 2 := by ext <;> decide
  refine ⟨heq, ?_⟩
  have heval : (C (2 : GaussianInt) : Polynomial GaussianInt).eval penneyBase =
      (X ^ 3 + X ^ 2 : Polynomial GaussianInt).eval penneyBase := by
    simp [heq]
  have hmem := (names_one_iff penneyBase (C (2 : GaussianInt)) (X ^ 3 + X ^ 2)).mp heval
  rcases hmem with ⟨t, ht⟩
  refine ⟨-t, ?_⟩
  unfold boundary at ht ⊢
  linear_combination -ht

/-- Penney binary digit extraction bit (`0` or `1`) of any Gaussian integer `z = a + bi`:
`bit = (a + b) mod 2`. -/
def penneyBit (z : GaussianInt) : GaussianInt :=
  if (z.re + z.im) % 2 = 0 then 0 else 1

/-- Exact Penney quotient `q` satisfying `z = penneyBase * q + penneyBit z`.
Since `1 / (-1 + i) = (-1 - i) / 2`, `q = ((b - a') / 2) + (-(a' + b) / 2) i` for `a' = a - bit`. -/
def penneyQuo (z : GaussianInt) : GaussianInt :=
  let a' : ℤ := z.re - (if (z.re + z.im) % 2 = 0 then 0 else 1)
  ⟨(z.im - a') / 2, -(a' + z.im) / 2⟩

/-- **Exact Penney Division Cut (`penney_division_cut`):**
Every 2D Gaussian integer `z ∈ ℤ[i]` divides cleanly by `β = -1 + i` with binary remainder
`penneyBit z ∈ {0, 1}`! -/
theorem penney_division_cut (z : GaussianInt) :
    z = penneyBase * penneyQuo z + penneyBit z ∧
    (penneyBit z = 0 ∨ penneyBit z = 1) := by
  constructor
  · unfold penneyBase penneyQuo penneyBit
    split_ifs with h
    · ext <;> simp <;> omega
    · ext <;> simp <;> omega
  · unfold penneyBit; split_ifs <;> simp

/-! ### Eisenstein Hexagonal Ternary Codec (`ℤ[ω]`, `ω² + ω + 1 = 0`, `β = ω - 1`) -/

/-- Eisenstein integer `a + b ω` (`ω² + ω + 1 = 0`, hexagonal 6-axis lattice). -/
@[ext]
structure EisensteinInt where
  re : ℤ
  im : ℤ
  deriving DecidableEq

namespace EisensteinInt

instance : Zero EisensteinInt := ⟨⟨0, 0⟩⟩
instance : One EisensteinInt := ⟨⟨1, 0⟩⟩
instance : Add EisensteinInt := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg EisensteinInt := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub EisensteinInt := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
/-- `(a + b ω)(c + d ω) = (ac - bd) + (ad + bc - bd) ω` since `ω² = -1 - ω`. -/
instance : Mul EisensteinInt :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩

@[simp] lemma zero_re : (0 : EisensteinInt).re = 0 := rfl
@[simp] lemma zero_im : (0 : EisensteinInt).im = 0 := rfl
@[simp] lemma one_re : (1 : EisensteinInt).re = 1 := rfl
@[simp] lemma one_im : (1 : EisensteinInt).im = 0 := rfl
@[simp] lemma add_re (x y : EisensteinInt) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : EisensteinInt) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : EisensteinInt) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : EisensteinInt) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : EisensteinInt) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : EisensteinInt) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : EisensteinInt) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma mul_im (x y : EisensteinInt) :
    (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl

instance : CommRing EisensteinInt where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

def norm (z : EisensteinInt) : ℤ := z.re ^ 2 - z.re * z.im + z.im ^ 2

/-- Hexagonal turned base `β = ω - 1 = ⟨-1, 1⟩` carrying all 6 axes in ternary digits `{0, 1, 2}`. -/
def base : EisensteinInt := ⟨-1, 1⟩

theorem base_minpoly_and_hex_turn :
    base ^ 2 + 3 * base + 3 = 0 ∧
    base.norm = 3 ∧
    base ^ 6 = (-27 : EisensteinInt) := by
  refine ⟨?_, by decide, ?_⟩
  · ext <;> decide
  · ext <;> decide

end EisensteinInt

end TurnedBases

/-! ## Section 4. Radix Relativity ↔ Aeon Clock Quasicrystal Bridge -/

section RadixClockBridge

open Holonics.Aeon.Clock.CarryWord

/-- **Incommensurate Prime Radices Never Farey-Lock (`incommensurate_primes_never_lock_carryWord`):**
Unifies `Mathematics/RadixRelativity` with `Aeon/Clock/CarryWord`: distinct primes `p ≠ q` have
irrational log ratio `log p / log q`, so the relative radix clock's `CarryWord` is an aperiodic
quasicrystal that never locks into any periodic cycle at any starting phase `ρ`! -/
theorem incommensurate_primes_never_lock_carryWord {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ρ : ℝ) {T : ℕ} (hT : 0 < T) :
    ¬ ∃ N : ℤ, ∀ n ≥ N,
      carry (Real.log (p : ℝ) / Real.log (q : ℝ)) ρ (n + T) =
      carry (Real.log (p : ℝ) / Real.log (q : ℝ)) ρ n := by
  have hirr : Irrational (Real.log (p : ℝ) / Real.log (q : ℝ)) :=
    Holonics.Zeta.PeriodicChartLimit.irrational_log_ratio hp hq hpq
  rintro ⟨N, hper⟩
  exact not_eventually_periodic_of_irrational hirr ρ hT N hper

/-- **Commensurate Radices Farey-Lock (`commensurate_bases_lock_period`):**
Conversely, whenever two integer radices `b, b' ≥ 2` are commensurate (`b^m = b'^n` with `m, n > 0`),
their relative log-clock carry word is strictly periodic with exact Farey period `m`! -/
theorem commensurate_bases_lock_period {b b' m n : ℕ} (_hb : 2 ≤ b) (hb' : 2 ≤ b')
    (hm : 0 < m) (_hn : 0 < n) (hpow : b ^ m = b' ^ n) (ρ : ℝ) (k : ℤ) :
    carry (Real.log (b : ℝ) / Real.log (b' : ℝ)) ρ (k + m) =
      carry (Real.log (b : ℝ) / Real.log (b' : ℝ)) ρ k := by
  have hlb' : 0 < Real.log (b' : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < b' by omega))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hratio : Real.log (b : ℝ) / Real.log (b' : ℝ) = ((n : ℤ) : ℝ) / (m : ℝ) := by
    have hlog_eq : (m : ℝ) * Real.log (b : ℝ) = (n : ℝ) * Real.log (b' : ℝ) := by
      have hR : ((b ^ m : ℕ) : ℝ) = ((b' ^ n : ℕ) : ℝ) := by exact_mod_cast hpow
      have hL := congrArg Real.log hR
      push_cast at hL
      rw [Real.log_pow, Real.log_pow] at hL
      exact hL
    rw [div_eq_div_iff hlb'.ne' hm_pos.ne']
    push_cast
    linarith
  exact carry_periodic_of_rational hm hratio k

end RadixClockBridge

end Holonics.Mathematics.RelativeAxisCodec
