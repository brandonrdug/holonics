import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic
import HolonicsResearch.HNN.NormalPhases
import HolonicsResearch.Zeta.PeriodicChartLimit

/-!
# Radix Relativity: Finite Carry iff Algebraic Base, Exponential Period, and Non-Normality of Rationals

Formalizes `docs/atlas/arithmetic.tsv` rows:
- `radix.finite-carry-algebraic` (L203): a positional base `β` admits a finite value-preserving
  carry rewrite rule if and only if `β` is algebraic over `ℤ`; hence transcendental constants
  (`e`, `π`) cannot serve as local digit stores and live as chart constraints (`y' = y`,
  `ker exp = 2πiℤ`).
- `ratio.pi-period-of-exp` (L213): `Complex.exp z = 1 ↔ ∃ k : ℤ, z = k * (2πi)`, and for every
  odd prime `p`, `log p / log 2` is irrational (`PeriodicChartLimit.irrational_log_ratio`),
  proving why prime counts never terminate in a fixed binary log register.
- `radix.normal-shift-equidistribution` & `radix.normal-readers-independent` (L206, L214):
  commensurability of radices `CommensurateBases b b' ↔ ∃ q : ℚ, log b / log b' = q`,
  incommensurability of distinct primes, and proof that every eventually periodic digit sequence
  — in particular the base-`b` digit expansion of any rational `q : ℚ` — fails
  `Holonics.NormalPhases.Normal`.

No `sorry`, no custom axioms, no `native_decide`.
-/

set_option autoImplicit false

namespace Holonics.Mathematics.RadixRelativity

open Filter Finset Real
open scoped Topology

/-! ## Section 1. Finite Carry Rules iff Algebraic Base (`radix.finite-carry-algebraic`) -/

section FiniteCarry

/-- A base `β : ℝ` admits a finite carry rule if two distinct integer-coefficient finite digit
words evaluate to the same real value at `β`. -/
def HasFiniteCarryRule (β : ℝ) : Prop :=
  ∃ u v : Polynomial ℤ, u ≠ v ∧ Polynomial.aeval β u = Polynomial.aeval β v

/-- **`radix.finite-carry-algebraic`:** A real base `β` has a finite carry rewrite rule if and
only if `β` is algebraic over `ℤ`. -/
theorem hasFiniteCarryRule_iff_isAlgebraic (β : ℝ) :
    HasFiniteCarryRule β ↔ IsAlgebraic ℤ β := by
  constructor
  · rintro ⟨u, v, huv, heq⟩
    refine ⟨u - v, sub_ne_zero.mpr huv, ?_⟩
    rw [map_sub, heq, sub_self]
  · rintro ⟨p, hp, hpe⟩
    refine ⟨p, 0, hp, ?_⟩
    simpa [map_zero] using hpe

/-- A transcendental base (such as `e` or `π`) admits no finite carry rewrite rule: it lives as a
chart constraint, never as a finite-carry digit basis. -/
theorem transcendental_no_finite_carry {β : ℝ} (hβ : Transcendental ℤ β) :
    ¬ HasFiniteCarryRule β := by
  rw [hasFiniteCarryRule_iff_isAlgebraic]
  exact hβ

/-- **`ratio.pi-period-of-exp`:** The kernel of `Complex.exp` is exactly `2πiℤ`. -/
theorem exp_period_ker (z : ℂ) :
    Complex.exp z = 1 ↔ ∃ k : ℤ, z = (k : ℂ) * (2 * Real.pi * Complex.I) :=
  Complex.exp_eq_one_iff

/-- For every prime `p ≠ 2`, `log p / log 2` is irrational: prime-count logarithms never terminate
in a finite binary register, requiring dynamic enclosures. -/
theorem log_prime_not_dyadic_rational {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    Irrational (Real.log p / Real.log 2) :=
  Holonics.Zeta.PeriodicChartLimit.irrational_log_ratio hp Nat.prime_two h2

end FiniteCarry

/-! ## Section 2. Commensurate Radices (`radix.normal-readers-independent`) -/

section Commensurability

/-- Two integer radices `b, b'` are commensurate iff they share a common positive power
`b^m = b'^n`. -/
def CommensurateBases (b b' : ℕ) : Prop :=
  ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ b ^ m = b' ^ n

/-- Two bases `b, b' ≥ 2` are commensurate iff `log b / log b'` is rational. -/
theorem commensurateBases_iff_log_ratio_rat {b b' : ℕ} (hb : 2 ≤ b) (hb' : 2 ≤ b') :
    CommensurateBases b b' ↔ ∃ q : ℚ, Real.log (b : ℝ) / Real.log (b' : ℝ) = q := by
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hb'_gt1 : (1 : ℝ) < (b' : ℝ) := by exact_mod_cast (show 1 < b' by omega)
  have hlb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  have hlb'_pos : 0 < Real.log (b' : ℝ) := Real.log_pos hb'_gt1
  constructor
  · rintro ⟨m, n, hm, hn, heq⟩
    refine ⟨(n : ℚ) / (m : ℚ), ?_⟩
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hlog : Real.log ((b ^ m : ℕ) : ℝ) = Real.log ((b' ^ n : ℕ) : ℝ) := by rw [heq]
    push_cast at hlog
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast
    rw [div_eq_div_iff hlb'_pos.ne' hm_ne]
    linarith
  · rintro ⟨q, hq⟩
    have hq_pos : (0 : ℚ) < q := by
      have : (0 : ℝ) < (q : ℝ) := hq ▸ div_pos hlb_pos hlb'_pos
      exact_mod_cast this
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
    let n : ℕ := q.num.toNat
    let m : ℕ := q.den
    have hn_pos : 0 < n := by omega
    have hm_pos : 0 < m := q.pos
    have hq_eq : (q : ℝ) = (n : ℝ) / (m : ℝ) := by
      have hqn : (q.num : ℝ) = (n : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hnum_pos.le).symm
      rw [← hqn]
      exact_mod_cast (Rat.num_div_den q).symm
    rw [hq_eq, div_eq_div_iff hlb'_pos.ne' (by exact_mod_cast hm_pos.ne')] at hq
    have hpow_eq : ((b ^ m : ℕ) : ℝ) = ((b' ^ n : ℕ) : ℝ) := by
      have h1 : Real.log ((b ^ m : ℕ) : ℝ) = Real.log ((b' ^ n : ℕ) : ℝ) := by
        push_cast
        rw [Real.log_pow, Real.log_pow]
        linarith
      have hbm : (0 : ℝ) < ((b ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos (show 0 < b by omega)
      have hbn : (0 : ℝ) < ((b' ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos (show 0 < b' by omega)
      exact Real.log_injOn_pos (Set.mem_Ioi.mpr hbm) (Set.mem_Ioi.mpr hbn) h1
    exact ⟨m, n, hm_pos, hn_pos, by exact_mod_cast hpow_eq⟩

/-- Distinct primes generate incommensurate radices (e.g., binary vs ternary readers are
independent). -/
theorem distinct_primes_incommensurate {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ¬ CommensurateBases p q := by
  rw [commensurateBases_iff_log_ratio_rat hp.two_le hq.two_le]
  rintro ⟨r, hr⟩
  exact Holonics.Zeta.PeriodicChartLimit.irrational_log_ratio hp hq hpq ⟨r, hr.symm⟩

end Commensurability

/-! ## Section 3. Eventual Periodicity and Non-Normality of Rationals -/

section Normality

/-- The `n`-th base-`b` fractional digit of `x : ℝ`, via the shift `x ↦ {b^n x}` (`T_b^n(x)`). -/
noncomputable def baseDigit (b : ℕ) (hb : 2 ≤ b) (x : ℝ) (n : ℕ) : Fin b :=
  ⟨Int.toNat ⌊(b : ℝ) * Int.fract ((b : ℝ) ^ n * x)⌋, by
    have h0 : 0 ≤ Int.fract ((b : ℝ) ^ n * x) := Int.fract_nonneg _
    have h1 : Int.fract ((b : ℝ) ^ n * x) < 1 := Int.fract_lt_one _
    have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hmul0 : 0 ≤ (b : ℝ) * Int.fract ((b : ℝ) ^ n * x) := mul_nonneg hb0.le h0
    have hmul1 : (b : ℝ) * Int.fract ((b : ℝ) ^ n * x) < (b : ℝ) := by nlinarith
    have hfl : ⌊(b : ℝ) * Int.fract ((b : ℝ) ^ n * x)⌋ < (b : ℤ) :=
      Int.floor_lt.mpr hmul1
    have hfl0 : 0 ≤ ⌊(b : ℝ) * Int.fract ((b : ℝ) ^ n * x)⌋ := Int.floor_nonneg.mpr hmul0
    omega⟩

/-- **Eventual periodicity destroys normality (`eventually_periodic_not_normal`):**
Any sequence over an alphabet of size `≥ 2` that is eventually periodic fails
`Holonics.NormalPhases.Normal` (a periodic orbit visits at most `per` blocks of length `per`,
never all `|A|^per` blocks). -/
theorem eventually_periodic_not_normal {A : Type*} [Fintype A] [DecidableEq A]
    (hcard : 2 ≤ Fintype.card A) {s : ℕ → A}
    (hper : ∃ pre per : ℕ, 0 < per ∧ ∀ n ≥ pre, s (n + per) = s n) :
    ¬ Holonics.NormalPhases.Normal s := by
  intro hnorm
  rcases hper with ⟨pre, per, hper_pos, hs_per⟩
  -- Pick block length k = per + 1: after index pre, block s k t takes at most `per` distinct values
  -- (determined by t % per), while |Fin k → A| = |A|^(per+1) > per.
  let k : ℕ := per + 1
  have hlt_card : per < Fintype.card (Fin k → A) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have h2pow : per < 2 ^ (per + 1) := by
      calc per < per + 1 := Nat.lt_succ_self per
        _ < 2 ^ (per + 1) := Nat.lt_two_pow_self
    exact h2pow.trans_le (Nat.pow_le_pow_left hcard k)
  let visited : Finset (Fin k → A) := (Finset.range per).image (fun r => Holonics.NormalPhases.block s k (pre + r))
  have hvis_card : visited.card ≤ per :=
    Finset.card_image_le.trans (by rw [Finset.card_range])
  have hne_univ : visited ≠ Finset.univ := by
    intro heq
    have := hvis_card
    rw [heq, Finset.card_univ] at this
    omega
  obtain ⟨w, hw_not⟩ : ∃ w : Fin k → A, w ∉ visited := by
    by_contra hall
    push Not at hall
    exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
  -- Every t ≥ pre has block s k t ∈ visited, hence block s k t ≠ w.
  have hshift_eq : ∀ q t : ℕ, pre ≤ t → s (t + q * per) = s t := by
    intro q
    induction q with
    | zero => intro t _; simp
    | succ q ih =>
        intro t ht
        have hstep : t + (q + 1) * per = (t + q * per) + per := by ring
        rw [hstep, hs_per _ (by omega), ih t ht]
  have hne_after : ∀ t ≥ pre, Holonics.NormalPhases.block s k t ≠ w := by
    intro t ht heq
    apply hw_not
    refine Finset.mem_image.mpr ⟨(t - pre) % per, Finset.mem_range.mpr (Nat.mod_lt _ hper_pos), ?_⟩
    rw [← heq]
    funext i
    unfold Holonics.NormalPhases.block
    have ht_decomp : t + i.val = (pre + (t - pre) % per + i.val) + ((t - pre) / per) * per := by
      have hdiv := Nat.div_add_mod (t - pre) per
      rw [mul_comm] at hdiv
      omega
    rw [ht_decomp, hshift_eq _ _ (by omega)]
  -- Therefore the empirical frequency of w is ≤ pre / n → 0, contradicting 1 / |A|^k > 0.
  have hlim_w := (Holonics.NormalPhases.normal_iff s).mp hnorm k w
  have hlim_zero : Tendsto (Holonics.NormalPhases.mean (fun t => if Holonics.NormalPhases.block s k t = w then (1 : ℝ) else 0))
      atTop (𝓝 0) := by
    have hbound : ∀ n ≥ 1,
        0 ≤ Holonics.NormalPhases.mean (fun t => if Holonics.NormalPhases.block s k t = w then (1 : ℝ) else 0) n ∧
        Holonics.NormalPhases.mean (fun t => if Holonics.NormalPhases.block s k t = w then (1 : ℝ) else 0) n ≤ (pre : ℝ) / (n : ℝ) := by
      intro n hn
      unfold Holonics.NormalPhases.mean
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      constructor
      · exact div_nonneg (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num) hn_pos.le
      · rw [div_le_div_iff_of_pos_right hn_pos]
        calc ∑ i ∈ Finset.range n, (if Holonics.NormalPhases.block s k i = w then (1 : ℝ) else 0)
            ≤ ∑ i ∈ Finset.range (max n pre), (if Holonics.NormalPhases.block s k i = w then (1 : ℝ) else 0) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · exact Finset.range_mono (le_max_left n pre)
              · intro i _ _; split_ifs <;> norm_num
          _ = ∑ i ∈ Finset.range pre, (if Holonics.NormalPhases.block s k i = w then (1 : ℝ) else 0) := by
              symm
              apply Finset.sum_subset (Finset.range_mono (le_max_right n pre))
              intro i _ hi_not
              have hge : pre ≤ i := by
                rw [Finset.mem_range] at hi_not; omega
              simp [hne_after i hge]
          _ ≤ ∑ _i ∈ Finset.range pre, (1 : ℝ) := by
              apply Finset.sum_le_sum
              intro i _; split_ifs <;> norm_num
          _ = (pre : ℝ) := by simp
    have htop : Tendsto (fun n : ℕ => (pre : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact squeeze_zero' (eventually_atTop.mpr ⟨1, fun n hn => (hbound n hn).1⟩)
      (eventually_atTop.mpr ⟨1, fun n hn => (hbound n hn).2⟩) htop
  have hzero_eq : (1 : ℝ) / (Fintype.card A : ℝ) ^ k = 0 :=
    tendsto_nhds_unique hlim_w hlim_zero
  have hpos : (0 : ℝ) < (1 : ℝ) / (Fintype.card A : ℝ) ^ k := by
    have : (0 : ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast (show 0 < Fintype.card A by omega)
    positivity
  linarith

/-- Every rational number `q : ℚ` has an eventually periodic base-`b` digit expansion (by pigeonhole
on the finite residue space `Fin q.den`). -/
theorem rational_digits_eventually_periodic {b : ℕ} (hb : 2 ≤ b) (q : ℚ) :
    ∃ pre per : ℕ, 0 < per ∧ ∀ n ≥ pre, baseDigit b hb (q : ℝ) (n + per) = baseDigit b hb (q : ℝ) n := by
  let D : ℕ := q.den
  have hD : 0 < D := q.pos
  -- Track the fractional residue of (b^n * q) as an element of Fin D via ((b^n * q.num) mod D).
  let rem : ℕ → Fin D := fun n =>
    ⟨Int.toNat (((b : ℤ) ^ n * q.num) % (D : ℤ)), by
      have h0 : 0 ≤ ((b : ℤ) ^ n * q.num) % (D : ℤ) :=
        Int.emod_nonneg _ (by exact_mod_cast hD.ne')
      have hlt : ((b : ℤ) ^ n * q.num) % (D : ℤ) < (D : ℤ) :=
        Int.emod_lt_of_pos _ (by exact_mod_cast hD)
      omega⟩
  obtain ⟨fi, fj, hne_f, heq_f⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (D + 1) => rem k.val) (by simp)
  have hij_ne : fi.val ≠ fj.val := Fin.val_ne_of_ne hne_f
  obtain ⟨i, j, hij_lt, hij_eq⟩ : ∃ i j : ℕ, i < j ∧ rem i = rem j := by
    rcases lt_or_gt_of_ne hij_ne with h | h
    · exact ⟨fi.val, fj.val, h, heq_f⟩
    · exact ⟨fj.val, fi.val, h, heq_f.symm⟩
  refine ⟨i, j - i, by omega, ?_⟩
  -- Key lemma: Int.fract (b^n * q) = (rem n : ℝ) / D.
  have hfract : ∀ n, Int.fract ((b : ℝ) ^ n * (q : ℝ)) = ((rem n).val : ℝ) / (D : ℝ) := by
    intro n
    have hqR : (q : ℝ) = (q.num : ℝ) / (D : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    let numZ : ℤ := (b : ℤ) ^ n * q.num
    let qz : ℤ := numZ / (D : ℤ)
    have hdiv : (D : ℤ) * qz + numZ % (D : ℤ) = numZ := Int.mul_ediv_add_emod numZ (D : ℤ)
    have hrem_nn : 0 ≤ numZ % (D : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast hD.ne')
    have hrem_eq : ((rem n).val : ℤ) = numZ % (D : ℤ) :=
      Int.toNat_of_nonneg hrem_nn
    have hsplit : (b : ℝ) ^ n * (q : ℝ) = (qz : ℝ) + ((rem n).val : ℝ) / (D : ℝ) := by
      rw [hqR, mul_div_assoc']
      have hcast : (numZ : ℝ) = (D : ℝ) * (qz : ℝ) + ((rem n).val : ℝ) := by
        have hdiv' : (D : ℤ) * qz + ((rem n).val : ℤ) = numZ := by rwa [hrem_eq]
        exact_mod_cast hdiv'.symm
      have hlhs : (b : ℝ) ^ n * (q.num : ℝ) = (numZ : ℝ) := by unfold numZ; push_cast; rfl
      rw [hlhs, hcast, add_div, mul_div_cancel_left₀ _ hD_pos.ne']
    rw [hsplit]
    have hfrac_lt : ((rem n).val : ℝ) / (D : ℝ) < 1 := by
      rw [div_lt_one hD_pos]
      exact_mod_cast (rem n).isLt
    have hfrac_nn : 0 ≤ ((rem n).val : ℝ) / (D : ℝ) := by positivity
    rw [Int.fract_eq_iff.mpr ⟨hfrac_nn, hfrac_lt, ⟨qz, by ring⟩⟩]
  -- Induction shows rem (n + (j - i)) = rem n for all n ≥ i.
  have hrem_per : ∀ n ≥ i, rem (n + (j - i)) = rem n := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    apply Fin.ext
    have hmod_step : ∀ m : ℕ, ((b : ℤ) ^ (i + m + (j - i)) * q.num) % (D : ℤ) =
        ((b : ℤ) ^ (i + m) * q.num) % (D : ℤ) := by
      intro m
      have hij_mod : ((b : ℤ) ^ j * q.num) % (D : ℤ) = ((b : ℤ) ^ i * q.num) % (D : ℤ) := by
        have hval : (rem j).val = (rem i).val := congrArg Fin.val hij_eq.symm
        have h0i : 0 ≤ ((b : ℤ) ^ i * q.num) % (D : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hD.ne')
        have h0j : 0 ≤ ((b : ℤ) ^ j * q.num) % (D : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hD.ne')
        have hi_eq : (((rem i).val : ℤ)) = ((b : ℤ) ^ i * q.num) % (D : ℤ) := Int.toNat_of_nonneg h0i
        have hj_eq : (((rem j).val : ℤ)) = ((b : ℤ) ^ j * q.num) % (D : ℤ) := Int.toNat_of_nonneg h0j
        rw [← hj_eq, ← hi_eq, hval]
      have hexp1 : i + m + (j - i) = j + m := by omega
      rw [hexp1, pow_add, pow_add, show (b : ℤ) ^ j * (b : ℤ) ^ m * q.num =
          (b : ℤ) ^ m * ((b : ℤ) ^ j * q.num) by ring,
          show (b : ℤ) ^ i * (b : ℤ) ^ m * q.num =
          (b : ℤ) ^ m * ((b : ℤ) ^ i * q.num) by ring,
          Int.mul_emod, hij_mod, ← Int.mul_emod]
    change Int.toNat (((b : ℤ) ^ (i + d + (j - i)) * q.num) % (D : ℤ)) =
      Int.toNat (((b : ℤ) ^ (i + d) * q.num) % (D : ℤ))
    rw [hmod_step d]
  intro n hn
  apply Fin.ext
  unfold baseDigit
  dsimp only
  rw [hfract (n + (j - i)), hfract n, hrem_per n hn]

/-- **No rational number is normal in any integer base `b ≥ 2`** (`radix.normal-shift-equidistribution`,
bridging directly to `Holonics.NormalPhases.Normal`). -/
theorem rational_not_normal {b : ℕ} (hb : 2 ≤ b) (q : ℚ) :
    ¬ Holonics.NormalPhases.Normal (baseDigit b hb (q : ℝ)) :=
  eventually_periodic_not_normal (by simpa [Fintype.card_fin] using hb)
    (rational_digits_eventually_periodic hb q)

end Normality

end Holonics.Mathematics.RadixRelativity
