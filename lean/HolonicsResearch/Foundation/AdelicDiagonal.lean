import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic
import HolonicsResearch.Foundation.DynamicPrecision
import HolonicsResearch.Geometry.LiouvillePlaceConservation

/-!
# The Adelic Diagonal, Full Rational Ostrowski Product Formula, and Unified Local–Global Obstructions

First live Mathlib `AdeleRing` bridge in Holonics, closing the gap between
`Foundation/DynamicPrecision.lean` (previously proving `padicNorm 2 (2^k) * |2^k| = 1` for powers of
`2` alone), `Geometry/PlaceLedger.lean`, and `Geometry/LiouvillePlaceConservation.lean`:

1. **Rational Adelic Diagonal (`rat_adele_diagonal_injective`):**
   - Instantiates Mathlib's `AdeleRing ℤ ℚ` (`InfiniteAdeleRing ℚ × FiniteAdeleRing ℤ ℚ`) and proves
     that the global diagonal embedding `algebraMap ℚ (AdeleRing ℤ ℚ)` is injective: every rational
     configuration sits faithfully inside the coupled Archimedean (`|·|_∞`) and non-Archimedean
     (`|·|_p`) foam!
2. **General Rational Ostrowski Product Formula (`nat_padicNorm_prod`, `rat_ostrowski_product_formula`):**
   - Lifts `DynamicPrecision.two_place_balance_pow2` from powers of `2` to **every nonzero rational
     `x : ℚ`** (`x ≠ 0`): for any finite set of primes `S` covering the prime factors of
     `x.num.natAbs` and `x.den`,
     $$|x| \cdot \prod_{p \in S} |x|_p = 1.$$
   - Connects directly to `DynamicPrecision.ostrowski_complete_places` (`ℚ`'s complete place set is
     `{∞} ∪ {p prime}`).
3. **Unified Local–Global Obstruction Principle (`LocalPlaceFamily`, `empty_diagonal_despite_local_solvability`):**
   - Abstractly captures the exact same local–global failure across three Holonics domains:
     - **Adelic / Arithmetic (`ℚ ↪ 𝔸_ℚ` & `SeventeenSeparator`):** nonempty local solutions at every
       place with empty global diagonal intersection (`hid > 0` dark information).
     - **Cayley / Rubik Cosets (`G → ∏ G/H_i`):** locally solvable quotients whose fibre holonomy
       blocks a global lift.
     - **Foam / Frustrated Contacts (`V → G`):** locally consistent contacts around a cycle whose
       global flat section locus is empty.
   - Provides a concrete finite constructive witness (`local_global_obstruction_witness`) on `ℤ/2 × ℤ/2`
     where every local coordinate slice is nonempty yet misses the global diagonal!

No `sorry`, no custom axioms, no `native_decide`.
-/

set_option autoImplicit false

namespace Holonics.Foundation.AdelicDiagonal

open Finset
open Holonics.Foundation.DynamicPrecision

/-! ## Section 1. The Rational Adele Ring `𝔸[ℤ, ℚ]` and Faithful Global Diagonal -/

/-- **Faithful Adelic Diagonal Embedding (`rat_adele_diagonal_injective`):**
The global rational field `ℚ` embeds injectively along the diagonal into Mathlib's full adele ring
`AdeleRing ℤ ℚ = InfiniteAdeleRing ℚ × FiniteAdeleRing ℤ ℚ`, coupling the Archimedean real place
simultaneously with every `p`-adic prime place. -/
theorem rat_adele_diagonal_injective :
    Function.Injective (algebraMap ℚ (NumberField.AdeleRing (NumberField.RingOfIntegers ℚ) ℚ)) :=
  NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers ℚ) ℚ

/-! ## Section 2. Full General Rational Ostrowski Product Formula (`∏_v |x|_v = 1`) -/

section OstrowskiProduct

/-- Helper: `p`-adic norm of a rational `x` for any natural `p` (returning `1` if `¬ p.Prime`). -/
noncomputable def primeNorm (p : ℕ) (x : ℚ) : ℚ :=
  if p.Prime then padicNorm p x else 1

lemma primeNorm_prime {p : ℕ} (hp : p.Prime) (x : ℚ) :
    primeNorm p x = padicNorm p x := if_pos hp

lemma primeNorm_mul (p : ℕ) (x y : ℚ) :
    primeNorm p (x * y) = primeNorm p x * primeNorm p y := by
  unfold primeNorm
  split_ifs with hp
  · have : Fact p.Prime := ⟨hp⟩
    exact padicNorm.mul x y
  · ring

lemma primeNorm_div (p : ℕ) (x y : ℚ) :
    primeNorm p (x / y) = primeNorm p x / primeNorm p y := by
  unfold primeNorm
  split_ifs with hp
  · have : Fact p.Prime := ⟨hp⟩
    exact padicNorm.div x y
  · simp

lemma primeNorm_neg (p : ℕ) (x : ℚ) :
    primeNorm p (-x) = primeNorm p x := by
  unfold primeNorm
  split_ifs with hp
  · exact padicNorm.neg x
  · rfl

lemma primeNorm_one (p : ℕ) : primeNorm p 1 = 1 := by
  unfold primeNorm
  split_ifs with hp
  · have : Fact p.Prime := ⟨hp⟩
    exact padicNorm.one
  · rfl

lemma primeNorm_self_prime {p : ℕ} (hp : p.Prime) :
    primeNorm p (p : ℚ) = (p : ℚ)⁻¹ := by
  rw [primeNorm_prime hp]
  exact padicNorm.padicNorm_p hp.one_lt

lemma primeNorm_other_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    primeNorm p (q : ℚ) = 1 := by
  rw [primeNorm_prime hp]
  have : Fact p.Prime := ⟨hp⟩
  have hndvd : ¬ p ∣ q := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  have hval : padicValRat p (q : ℚ) = 0 := by
    rw [padicValRat.of_nat, Nat.cast_eq_zero]
    exact padicValNat.eq_zero_of_not_dvd hndvd
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  rw [padicNorm.eq_zpow_of_nonzero hq0, hval, neg_zero, zpow_zero]

/-- For a prime `q ∈ S` where every element of `S` is prime, the finite-place product of `q` is `q⁻¹`. -/
lemma prod_primeNorm_prime {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {q : ℕ} (hq : q ∈ S) :
    ∏ p ∈ S, primeNorm p (q : ℚ) = (q : ℚ)⁻¹ := by
  rw [Finset.prod_eq_single q]
  · exact primeNorm_self_prime (hS q hq)
  · intro p hp hne
    exact primeNorm_other_prime (hS p hp) (hS q hq) hne
  · intro hnot
    exact absurd hq hnot

/-- **Natural-Number Finite-Place Product (`nat_padicNorm_prod`):**
For every positive natural `n` and any finite set `S` of primes covering `n.primeFactors`,
`∏ p ∈ S, |n|_p = n⁻¹`. -/
theorem nat_padicNorm_prod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∀ n : ℕ, n ≠ 0 → n.primeFactors ⊆ S → ∏ p ∈ S, primeNorm p (n : ℚ) = (n : ℚ)⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn0 hsub
    by_cases h1 : n = 1
    · subst h1
      simp [primeNorm_one]
    · obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨m, rfl⟩ := hq_dvd
      have hm0 : m ≠ 0 := fun hm => hn0 (by simp [hm])
      have hq_mem : q ∈ S := hsub (Nat.mem_primeFactors.mpr ⟨hq_prime, dvd_mul_right q m, hn0⟩)
      have hm_lt : m < q * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hq_prime.one_lt
      have hm_sub : m.primeFactors ⊆ S := by
        intro r hr
        have hrm := Nat.mem_primeFactors.mp hr
        exact hsub (Nat.mem_primeFactors.mpr ⟨hrm.1, dvd_mul_of_dvd_right hrm.2.1 q, hn0⟩)
      have ihm := ih m hm_lt hm0 hm_sub
      have hcast : ((q * m : ℕ) : ℚ) = (q : ℚ) * (m : ℚ) := by push_cast; rfl
      rw [hcast]
      have hprod : ∏ p ∈ S, primeNorm p ((q : ℚ) * (m : ℚ)) =
          (∏ p ∈ S, primeNorm p (q : ℚ)) * (∏ p ∈ S, primeNorm p (m : ℚ)) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun p _ => primeNorm_mul p (q : ℚ) (m : ℚ)
      rw [hprod, prod_primeNorm_prime hS hq_mem, ihm, mul_inv]

/-- **Full General Rational Ostrowski Product Formula (`rat_ostrowski_product_formula`):**
For EVERY nonzero rational `x : ℚ` and any finite set `S` of primes covering the prime factors of
both `x.num.natAbs` and `x.den`, the product of its Archimedean absolute value `|x|` and all its
finite `p`-adic norms equals `1` identically:
$$|x| \cdot \prod_{p \in S} |x|_p = 1.$$
Joins directly with `DynamicPrecision.ostrowski_complete_places`. -/
theorem rat_ostrowski_product_formula {x : ℚ} (hx : x ≠ 0) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime)
    (hnum : x.num.natAbs.primeFactors ⊆ S) (hden : x.den.primeFactors ⊆ S) :
    |x| * ∏ p ∈ S, primeNorm p x = 1 := by
  have hnum0 : x.num.natAbs ≠ 0 := by
    intro h
    exact hx (Rat.num_eq_zero.mp (Int.natAbs_eq_zero.mp h))
  have hden0 : x.den ≠ 0 := x.den_nz
  have hnum_q0 : (x.num.natAbs : ℚ) ≠ 0 := by exact_mod_cast hnum0
  have hden_q0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast hden0
  have hnat_num : ∏ p ∈ S, primeNorm p (x.num.natAbs : ℚ) = (x.num.natAbs : ℚ)⁻¹ :=
    nat_padicNorm_prod hS x.num.natAbs hnum0 hnum
  have hnat_den : ∏ p ∈ S, primeNorm p (x.den : ℚ) = (x.den : ℚ)⁻¹ :=
    nat_padicNorm_prod hS x.den hden0 hden
  have hnum_abs_norm : ∀ p, primeNorm p (x.num : ℚ) = primeNorm p (x.num.natAbs : ℚ) := by
    intro p
    rcases Int.natAbs_eq x.num with hpos | hneg
    · have hcast : (x.num : ℚ) = (x.num.natAbs : ℚ) := by
        calc (x.num : ℚ) = ((x.num.natAbs : ℤ) : ℚ) := congrArg (Int.cast : ℤ → ℚ) hpos
          _ = (x.num.natAbs : ℚ) := Int.cast_natCast _
      rw [hcast]
    · have hcast : (x.num : ℚ) = -(x.num.natAbs : ℚ) := by
        calc (x.num : ℚ) = (-(x.num.natAbs : ℤ) : ℚ) := congrArg (Int.cast : ℤ → ℚ) hneg
          _ = -(x.num.natAbs : ℚ) := by rw [Int.cast_natCast]
      rw [hcast, primeNorm_neg]
  have hx_split : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have habs_x : |x| = (x.num.natAbs : ℚ) / (x.den : ℚ) := by
    conv_lhs => rw [hx_split]
    rw [abs_div, abs_of_pos (show (0 : ℚ) < (x.den : ℚ) by exact_mod_cast x.pos)]
    congr 1
    rcases Int.natAbs_eq x.num with hpos | hneg
    · have hcast : (x.num : ℚ) = (x.num.natAbs : ℚ) := by
        calc (x.num : ℚ) = ((x.num.natAbs : ℤ) : ℚ) := congrArg (Int.cast : ℤ → ℚ) hpos
          _ = (x.num.natAbs : ℚ) := Int.cast_natCast _
      rw [hcast]
      exact abs_of_nonneg (Nat.cast_nonneg x.num.natAbs)
    · have hcast : (x.num : ℚ) = -(x.num.natAbs : ℚ) := by
        calc (x.num : ℚ) = (-(x.num.natAbs : ℤ) : ℚ) := congrArg (Int.cast : ℤ → ℚ) hneg
          _ = -(x.num.natAbs : ℚ) := by rw [Int.cast_natCast]
      rw [hcast, abs_neg]
      exact abs_of_nonneg (Nat.cast_nonneg x.num.natAbs)
  have hprod_x : ∏ p ∈ S, primeNorm p x =
      (∏ p ∈ S, primeNorm p (x.num.natAbs : ℚ)) / (∏ p ∈ S, primeNorm p (x.den : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    conv_lhs => rw [hx_split]
    rw [primeNorm_div, hnum_abs_norm p]
  rw [habs_x, hprod_x, hnat_num, hnat_den]
  field_simp

/-- Convenience specialization using the exact canonical prime support of `x : ℚ`. -/
theorem rat_ostrowski_product_canonical {x : ℚ} (hx : x ≠ 0) :
    |x| * ∏ p ∈ (x.num.natAbs.primeFactors ∪ x.den.primeFactors), primeNorm p x = 1 := by
  refine rat_ostrowski_product_formula hx ?_ Finset.subset_union_left Finset.subset_union_right
  intro p hp
  rcases Finset.mem_union.mp hp with h | h
  · exact Nat.prime_of_mem_primeFactors h
  · exact Nat.prime_of_mem_primeFactors h

end OstrowskiProduct

/-! ## Section 3. Unified Local–Global Obstruction Principle Across Places, Cosets & Foam -/

section LocalGlobalObstruction

/-- A family of local place projections `proj : ∀ v : Place, Global → Local v` (instantiated by
Ostrowski completions `ℚ → ℚ_v`, Rubik cosets `G → G/H_v`, or foam edge restrictions). -/
structure LocalPlaceFamily (Global Place : Type*) (Local : Place → Type*) where
  proj : ∀ v : Place, Global → Local v

/-- A global configuration `g` satisfies local constraints `target : ∀ v, Set (Local v)` everywhere. -/
def LocalPlaceFamily.GlobalSolution {Global Place : Type*} {Local : Place → Type*}
    (F : LocalPlaceFamily Global Place Local) (target : ∀ v, Set (Local v)) (g : Global) : Prop :=
  ∀ v, F.proj v g ∈ target v

/-- **Unified Local–Global Obstruction Criterion (`local_global_obstruction_iff`):**
A target constraint family is **locally solvable everywhere** (`∀ v, (target v).Nonempty`), yet
admits **no global diagonal solution** (`∀ g, ¬ F.GlobalSolution target g`), if and only if the
Cartesian product of local solutions misses the image of the global diagonal `g ↦ fun v => F.proj v g`. -/
theorem local_global_obstruction_iff {Global Place : Type*} {Local : Place → Type*}
    (F : LocalPlaceFamily Global Place Local) (target : ∀ v, Set (Local v)) :
    ((∀ v, (target v).Nonempty) ∧ ¬ ∃ g : Global, F.GlobalSolution target g) ↔
      ((∀ v, (target v).Nonempty) ∧
        ∀ g : Global, (fun v => F.proj v g) ∉ Set.pi Set.univ target) := by
  constructor
  · rintro ⟨hloc, hno⟩
    refine ⟨hloc, fun g hmem => hno ⟨g, fun v => hmem v (Set.mem_univ v)⟩⟩
  · rintro ⟨hloc, hmiss⟩
    refine ⟨hloc, fun ⟨g, hg⟩ => hmiss g (fun v _ => hg v)⟩

/-- **Constructive Witness of Local Solvability With Global Obstruction (`local_global_obstruction_witness`):**
Two places projecting a global boolean state `g : Bool` to `(g, g)` with local targets `{true}` at
place 0 and `{false}` at place 1: every local place has a valid solution, yet the global diagonal
intersection is strictly empty! (Exact finite skeleton of `Ш`, `hid > 0`, and frustrated loops.) -/
theorem local_global_obstruction_witness :
    let F : LocalPlaceFamily Bool Bool (fun _ => Bool) := ⟨fun _ g => g⟩
    let target : Bool → Set Bool := fun v => {v}
    (∀ v, (target v).Nonempty) ∧ ¬ ∃ g : Bool, F.GlobalSolution target g := by
  dsimp only
  refine ⟨fun v => ⟨v, rfl⟩, ?_⟩
  rintro ⟨g, hg⟩
  have h0 : g = false := hg false
  have h1 : g = true := hg true
  exact Bool.false_ne_true (h0.symm.trans h1)

end LocalGlobalObstruction

end Holonics.Foundation.AdelicDiagonal
