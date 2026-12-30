/-
  Continuous Counterfactual Credit & Cliff-Free `told()` Law.

  Formalizes and resolves the coupled Epoch 3.2 `told()` / `lents_credit` defect:
  1. Exact cliff-free `told()` split-half law `floor((f + 1) * over / 2^16)`:
     proves exact equivalence with overflow-free 64-bit split-half arithmetic
     `(f + 1) * (over / 2^16) + ((f + 1) * (over % 2^16)) / 2^16`, monotonicity,
     64-bit non-overflow for `f, over ≤ 2^32`, smooth 1-step increment, and the
     truncation cliff of the legacy `over >> 8` rule (zeroing `over = 1..255`
     and collapsing `511 -> 256`).
  2. Refutation of the legacy `lents_credit` discontinuity:
     proves unit-step cliffs at both `gave = 0` (when `held = 0`) and `held = 0`
     (when `gave = 0`), proves sub-noise tilt changes trigger a full-scale debit
     jump `0 -> ≥ K - 1`, and checks the exact Epoch 3.2 `RINGS.txt` witnesses
     (`step 2091`: `gave = 462,741` -> `cr = 7, db = 65,528`;
      `step 2085`: `held = 65,535` -> `cr = 0, db = 65,536`).
  3. Unified continuous exposure-weighted credit law:
     `w(q, p) = max(q, p)`, `cr = w * p`, `db = w * (1 - p)` (with `q = held / W`,
     `p = gave / fy`), and comparison with the symmetric union exposure
     `w_union(q, p) = q + p - q * p`:
     proves conservation (`cr + db = w ≤ 1`), exact conditional unbiasedness
     (`cr / (cr + db) = p` whenever `w > 0`), vanishing at `(0, 0)`, exact
     agreement with the legacy law at `q = 1` and at `p = 1`, monotonicity in
     both `q` and `p`, global 2-Lipschitz continuity on `[0, 1]^2`, 1-Lipschitz
     bound at the origin, and minimality `max(q, p) ≤ q + p - q * p`.
  4. Discrete integer kernel theorems matching C23 (`src/simplex/simplex.c`),
     NVPTX (`src/simplex/moment.card.c`), and Python (`reference/simplex.py`):
     exact conservation `contCr + contDb ≤ exposureK ≤ K`, counterfactual and
     direct-hold linear bounds, `fy = 0` limit consistency, 64-bit non-overflow,
     strict hold-ratio decrease on every positive-debit miss, and exact Epoch 3.2
     witness verification (`step 2091`: `(0, 6)`; `step 2085`: `(0, 0)`).

  Pure Lean 4 core (Init/Nat/Int): zero Mathlib imports, zero sorry,
  zero custom axioms, zero native_decide.
-/

set_option autoImplicit false

namespace ContinuousCredit

/-! ### Part 1: Exact Cliff-Free `told()` Split-Half Arithmetic -/

/-- Legacy `told()` mass dropping the bottom 8 bits of `over` before scaling. -/
def toldOld (f over : Nat) : Nat := ((f + 1) * (over / 256)) / 256

/-- Exact cliff-free `told()` mass `floor((f + 1) * over / 2^16)`. -/
def toldExact (f over : Nat) : Nat := ((f + 1) * over) / 65536

/-- Overflow-free split-half evaluation used in C23 and NVPTX 64-bit registers. -/
def toldSplitGen (s a b : Nat) : Nat := a * (b / s) + (a * (b % s)) / s

/-- Exact specialization of `toldSplitGen` to `s = 2^16 = 65536`. -/
def toldSplit (f over : Nat) : Nat := toldSplitGen 65536 (f + 1) over

/-- General Euclidean split-half identity: exact for every positive radix `s`. -/
theorem toldSplitGen_eq (s a b : Nat) (hs : 0 < s) :
    toldSplitGen s a b = (a * b) / s := by
  unfold toldSplitGen
  have hb : b = s * (b / s) + b % s := (Nat.div_add_mod b s).symm
  have hmul : a * b = a * (b % s) + s * (a * (b / s)) := by
    calc
      a * b = a * (s * (b / s) + b % s) := by rw [← hb]
      _ = a * (s * (b / s)) + a * (b % s) := Nat.mul_add a _ _
      _ = s * (a * (b / s)) + a * (b % s) := by rw [Nat.mul_left_comm]
      _ = a * (b % s) + s * (a * (b / s)) := Nat.add_comm _ _
  rw [hmul, Nat.add_mul_div_left _ _ hs, Nat.add_comm]

/-- `toldSplit` computes `floor((f + 1) * over / 2^16)` with zero rounding loss. -/
theorem toldSplit_eq_toldExact (f over : Nat) :
    toldSplit f over = toldExact f over :=
  toldSplitGen_eq 65536 (f + 1) over (by decide)

/-- Legacy `toldOld` never exceeds `toldExact` (it strictly loses mass on sub-256 remainders). -/
theorem toldOld_le_toldExact (f over : Nat) :
    toldOld f over ≤ toldExact f over := by
  unfold toldOld toldExact
  have hdiv : ((f + 1) * (over / 256)) / 256 = ((f + 1) * (over / 256) * 256) / 65536 := by
    have h1 : 65536 = 256 * 256 := by decide
    rw [h1]
    have h2 : (f + 1) * (over / 256) * 256 = 256 * ((f + 1) * (over / 256)) := by
      rw [Nat.mul_comm]
    rw [h2, Nat.mul_div_mul_left _ _ (by decide : 0 < 256)]
  have hle : (f + 1) * (over / 256) * 256 ≤ (f + 1) * over := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left (f + 1) (Nat.div_mul_le_self over 256)
  rw [hdiv]
  exact Nat.div_le_div_right hle

/-- Legacy `over >> 8` truncation cliff: zeroes `over = 255` and collapses `511 -> 256`. -/
theorem toldOld_truncation_cliff :
    toldOld 257 255 = 0 ∧
    toldExact 257 255 = 1 ∧
    toldOld 1000 511 = toldOld 1000 256 ∧
    toldExact 1000 256 < toldExact 1000 511 := by
  decide

/-- `toldExact` is monotone nondecreasing in `f`. -/
theorem toldExact_mono_f {f₁ f₂ over : Nat} (hf : f₁ ≤ f₂) :
    toldExact f₁ over ≤ toldExact f₂ over := by
  unfold toldExact
  exact Nat.div_le_div_right (Nat.mul_le_mul_right over (Nat.add_le_add_right hf 1))

/-- `toldExact` is monotone nondecreasing in `over`. -/
theorem toldExact_mono_over {f o₁ o₂ : Nat} (ho : o₁ ≤ o₂) :
    toldExact f o₁ ≤ toldExact f o₂ := by
  unfold toldExact
  exact Nat.div_le_div_right (Nat.mul_le_mul_left (f + 1) ho)

/-- Exact 1-step smoothness bound for `toldExact` when `over` increments by 1. -/
theorem toldExact_step_bound (f over : Nat) :
    toldExact f (over + 1) ≤ toldExact f over + (f + 1) / 65536 + 1 := by
  unfold toldExact
  rw [Nat.mul_add, Nat.mul_one]
  have h1 : (f + 1) * over = 65536 * (((f + 1) * over) / 65536) + ((f + 1) * over) % 65536 :=
    (Nat.div_add_mod _ 65536).symm
  have h2 : f + 1 = 65536 * ((f + 1) / 65536) + (f + 1) % 65536 :=
    (Nat.div_add_mod _ 65536).symm
  have hr1 : ((f + 1) * over) % 65536 < 65536 := Nat.mod_lt _ (by decide)
  have hr2 : (f + 1) % 65536 < 65536 := Nat.mod_lt _ (by decide)
  omega

/-- Every intermediate value in `toldSplit` fits strictly inside 64-bit unsigned arithmetic
    for all `f, over ≤ 2^32` (matching `WAVE = 2^32`, `top = 2^32`). -/
theorem toldSplit_no_u64_overflow (f over : Nat)
    (hf : f ≤ 4294967296) (ho : over ≤ 4294967296) :
    (f + 1) * (over / 65536) < 18446744073709551616 ∧
    (f + 1) * (over % 65536) < 18446744073709551616 ∧
    toldSplit f over < 18446744073709551616 := by
  have hhi : over / 65536 ≤ 65536 := by omega
  have hlo : over % 65536 < 65536 := Nat.mod_lt over (by decide)
  have ha : f + 1 ≤ 4294967297 := by omega
  have hp1 : (f + 1) * (over / 65536) ≤ 4294967297 * 65536 :=
    Nat.mul_le_mul ha hhi
  have hp2 : (f + 1) * (over % 65536) ≤ 4294967297 * 65535 :=
    Nat.mul_le_mul ha (by omega)
  unfold toldSplit toldSplitGen
  have hd2 : ((f + 1) * (over % 65536)) / 65536 ≤ 4294967297 := by omega
  omega

/-! ### Part 2: Unit-Step Discontinuity of Legacy `lents_credit` -/

/-- Legacy credit numerator in parts of `K`. -/
def oldCr (K fy held gave : Nat) : Nat :=
  if held = 0 ∧ gave = 0 then 0 else (gave * K) / fy

/-- Legacy debit numerator in parts of `K`. -/
def oldDb (K fy held gave : Nat) : Nat :=
  if held = 0 ∧ gave = 0 then 0 else ((fy - gave) * K) / fy

/-- **Counterfactual unit-step discontinuity at `gave = 0` (`held = 0`)**:
    A single unit of counterfactual mass `gave = 1` out of any `fy ≥ K` triggers
    debit at least `K - 1`, whereas `gave = 0` yields debit `0`. -/
theorem old_cf_unit_step_discontinuity (K fy : Nat) (hK : 1 ≤ K) (hfy : K ≤ fy) :
    oldDb K fy 0 0 = 0 ∧ K - 1 ≤ oldDb K fy 0 1 := by
  refine ⟨rfl, ?_⟩
  unfold oldDb
  have hne : ¬((0 : Nat) = 0 ∧ (1 : Nat) = 0) := by decide
  rw [if_neg hne]
  have hpos : 0 < fy := by omega
  rw [Nat.le_div_iff_mul_le hpos]
  have h1 : (K - 1) * fy ≤ (fy - 1) * K := by
    have hKsub : (K - 1) * fy = K * fy - fy := by
      rw [Nat.sub_mul, Nat.one_mul]
    have hfysub : (fy - 1) * K = fy * K - K := by
      rw [Nat.sub_mul, Nat.one_mul]
    rw [hKsub, hfysub, Nat.mul_comm K fy]
    omega
  exact h1

/-- **Direct-hold unit-step discontinuity at `held = 0` (`gave = 0`)**:
    Any positive direct hold `held > 0`, however tiny, triggers full debit `K`. -/
theorem old_held_unit_step_discontinuity (K fy held : Nat) (hfy : 0 < fy) (hh : 0 < held) :
    oldDb K fy 0 0 = 0 ∧ oldDb K fy held 0 = K := by
  refine ⟨rfl, ?_⟩
  unfold oldDb
  have hne : ¬(held = 0 ∧ (0 : Nat) = 0) := fun h => Nat.ne_of_gt hh h.1
  rw [if_neg hne, Nat.sub_zero, Nat.mul_div_right _ hfy]

/-- **Sub-noise tilt instability theorem**:
    Fixing the `over >> 8` truncation cliff moves `over = 255` from `0` mass (`toldOld`)
    to positive mass (`toldExact`), which flips legacy `oldDb` from `0` to `≥ K - 1`. -/
theorem sub_noise_tilt_flips_old_debit :
    let K := 65536
    let fy := 4294967296
    let f := 257
    let over := 255
    toldOld f over = 0 ∧
    toldExact f over = 1 ∧
    oldDb K fy 0 (toldOld f over) = 0 ∧
    K - 1 ≤ oldDb K fy 0 (toldExact f over) := by
  decide

/-! ### Part 3: Unified Continuous Exposure-Weighted Law (Exact Rational Numerators)

    Normalized coordinates `(q, p) = (qn / D, pn / D) ∈ [0, 1]^2` for `D > 0`,
    `qn ≤ D`, `pn ≤ D`.
    All credit/debit numerators stand over common denominator `D^2`, avoiding
    any floating-point or external library dependency. -/

/-- Exact rational numerator of `w_max(q, p) * p` over `D^2`, where `w_max = max(q, p)`. -/
def maxCrNum (qn pn : Nat) : Nat := max qn pn * pn

/-- Exact rational numerator of `w_max(q, p) * (1 - p)` over `D^2`. -/
def maxDbNum (D qn pn : Nat) : Nat := max qn pn * (D - pn)

/-- Exact rational numerator of `w_union(q, p) = q + p - q * p` over `D^2`. -/
def unionWeightNum (D qn pn : Nat) : Nat := qn * D + pn * D - qn * pn

/-- Exact rational numerator of `w_union(q, p) * p` over `D^4`. -/
def unionCrNum (D qn pn : Nat) : Nat := unionWeightNum D qn pn * pn

/-- Exact rational numerator of `w_union(q, p) * (1 - p)` over `D^4`. -/
def unionDbNum (D qn pn : Nat) : Nat := unionWeightNum D qn pn * (D - pn)

/-- Exact conservation for `max`: `cr + db = max(q, p) * D ≤ D^2`. -/
theorem max_conservation (D qn pn : Nat) (hq : qn ≤ D) (hp : pn ≤ D) :
    maxCrNum qn pn + maxDbNum D qn pn = max qn pn * D ∧
    maxCrNum qn pn + maxDbNum D qn pn ≤ D * D := by
  have heq : maxCrNum qn pn + maxDbNum D qn pn = max qn pn * D := by
    unfold maxCrNum maxDbNum
    rw [← Nat.mul_add, Nat.add_sub_cancel' hp]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact Nat.mul_le_mul_right D (Nat.max_le.mpr ⟨hq, hp⟩)

/-- Exact conditional unbiasedness: whenever exposure is positive, `cr / (cr + db) = p`. -/
theorem max_unbiased_ratio (D qn pn : Nat) (hp : pn ≤ D) :
    maxCrNum qn pn * D = (maxCrNum qn pn + maxDbNum D qn pn) * pn := by
  unfold maxCrNum maxDbNum
  rw [← Nat.mul_add, Nat.add_sub_cancel' hp, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm pn D]

/-- Exact vanishing at the origin `(0, 0)`. -/
theorem max_vanishes_at_zero (D : Nat) :
    maxCrNum 0 0 = 0 ∧ maxDbNum D 0 0 = 0 := by
  simp [maxCrNum, maxDbNum]

/-- Exact agreement with the legacy credit law when the junction holds the full wave (`q = 1`). -/
theorem max_agrees_full_wave (D pn : Nat) (hp : pn ≤ D) :
    maxCrNum D pn = D * pn ∧ maxDbNum D D pn = D * (D - pn) := by
  have hm : max D pn = D := Nat.max_eq_left hp
  simp [maxCrNum, maxDbNum, hm]

/-- Exact agreement with the legacy credit law when the junction explains all of `y` (`p = 1`). -/
theorem max_agrees_full_share (D qn : Nat) (hq : qn ≤ D) :
    maxCrNum qn D = D * D ∧ maxDbNum D qn D = 0 := by
  have hm : max qn D = D := Nat.max_eq_right hq
  simp [maxCrNum, maxDbNum, hm]

/-- Counterfactual branch (`q = 0`): credit is `p^2`, debit is `p(1 - p)`, total weight is `p`. -/
theorem max_cf_branch (D pn : Nat) (hp : pn ≤ D) :
    maxCrNum 0 pn = pn * pn ∧
    maxDbNum D 0 pn = pn * (D - pn) ∧
    maxCrNum 0 pn + maxDbNum D 0 pn = pn * D ∧
    maxDbNum D 0 pn ≤ pn * D := by
  have hm : max 0 pn = pn := Nat.max_eq_right (Nat.zero_le pn)
  refine ⟨by simp [maxCrNum, hm], by simp [maxDbNum, hm], ?_, ?_⟩
  · simp [maxCrNum, maxDbNum, hm, ← Nat.mul_add, Nat.add_sub_cancel' hp]
  · simp only [maxDbNum, hm]
    exact Nat.mul_le_mul_left pn (Nat.sub_le D pn)

private theorem max_mono {a₁ b₁ a₂ b₂ : Nat} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    max a₁ b₁ ≤ max a₂ b₂ := by
  exact Nat.max_le.mpr ⟨Nat.le_trans ha (Nat.le_max_left a₂ b₂), Nat.le_trans hb (Nat.le_max_right a₂ b₂)⟩

/-- Credit is monotone nondecreasing in attributed accuracy `p`. -/
theorem max_cr_mono_p {qn p₁ p₂ : Nat} (hp : p₁ ≤ p₂) :
    maxCrNum qn p₁ ≤ maxCrNum qn p₂ := by
  unfold maxCrNum
  exact Nat.mul_le_mul (max_mono (Nat.le_refl qn) hp) hp

/-- Credit is monotone nondecreasing in direct exposure `q`. -/
theorem max_cr_mono_q {q₁ q₂ pn : Nat} (hq : q₁ ≤ q₂) :
    maxCrNum q₁ pn ≤ maxCrNum q₂ pn := by
  unfold maxCrNum
  exact Nat.mul_le_mul_right pn (max_mono hq (Nat.le_refl pn))

/-- Debit is monotone nondecreasing in direct exposure `q`. -/
theorem max_db_mono_q (D : Nat) {q₁ q₂ pn : Nat} (hq : q₁ ≤ q₂) :
    maxDbNum D q₁ pn ≤ maxDbNum D q₂ pn := by
  unfold maxDbNum
  exact Nat.mul_le_mul_right (D - pn) (max_mono hq (Nat.le_refl pn))

private def absDiff (a b : Nat) : Nat := if a ≤ b then b - a else a - b

private theorem absDiff_max_le (a₁ b₁ a₂ b₂ : Nat) :
    absDiff (max a₁ b₁) (max a₂ b₂) ≤ max (absDiff a₁ a₂) (absDiff b₁ b₂) := by
  unfold absDiff
  simp only [Nat.max_def]
  repeat' first | split | omega

private theorem absDiff_mul_le (D u₁ v₁ u₂ v₂ : Nat)
    (hu₁ : u₁ ≤ D) (hv₂ : v₂ ≤ D) :
    absDiff (u₁ * v₁) (u₂ * v₂) ≤ D * (absDiff u₁ u₂ + absDiff v₁ v₂) := by
  have h1 : absDiff (u₁ * v₁) (u₁ * v₂) ≤ D * absDiff v₁ v₂ := by
    unfold absDiff
    by_cases hv : v₁ ≤ v₂
    · simp only [hv, ↓reduceIte]
      have hmul : u₁ * v₁ ≤ u₁ * v₂ := Nat.mul_le_mul_left u₁ hv
      simp only [hmul, ↓reduceIte, ← Nat.mul_sub]
      exact Nat.mul_le_mul_right (v₂ - v₁) hu₁
    · simp only [hv, ↓reduceIte]
      have hgt : v₂ ≤ v₁ := Nat.le_of_not_ge hv
      have hmul : ¬(u₁ * v₁ ≤ u₁ * v₂) → u₁ * v₂ ≤ u₁ * v₁ := fun _ => Nat.mul_le_mul_left u₁ hgt
      by_cases hm : u₁ * v₁ ≤ u₁ * v₂
      · simp only [hm, ↓reduceIte]
        have heq : u₁ * v₁ = u₁ * v₂ := Nat.le_antisymm hm (Nat.mul_le_mul_left u₁ hgt)
        rw [heq, Nat.sub_self]
        exact Nat.zero_le _
      · simp only [hm, ↓reduceIte, ← Nat.mul_sub]
        exact Nat.mul_le_mul_right (v₁ - v₂) hu₁
  have h2 : absDiff (u₁ * v₂) (u₂ * v₂) ≤ D * absDiff u₁ u₂ := by
    unfold absDiff
    by_cases hu : u₁ ≤ u₂
    · simp only [hu, ↓reduceIte]
      have hmul : u₁ * v₂ ≤ u₂ * v₂ := Nat.mul_le_mul_right v₂ hu
      simp only [hmul, ↓reduceIte, ← Nat.sub_mul]
      rw [Nat.mul_comm (u₂ - u₁) v₂]
      exact Nat.mul_le_mul_right (u₂ - u₁) hv₂
    · simp only [hu, ↓reduceIte]
      have hgt : u₂ ≤ u₁ := Nat.le_of_not_ge hu
      by_cases hm : u₁ * v₂ ≤ u₂ * v₂
      · simp only [hm, ↓reduceIte]
        have heq : u₁ * v₂ = u₂ * v₂ := Nat.le_antisymm hm (Nat.mul_le_mul_right v₂ hgt)
        rw [heq, Nat.sub_self]
        exact Nat.zero_le _
      · simp only [hm, ↓reduceIte, ← Nat.sub_mul]
        rw [Nat.mul_comm (u₁ - u₂) v₂]
        exact Nat.mul_le_mul_right (u₁ - u₂) hv₂
  have htri : absDiff (u₁ * v₁) (u₂ * v₂) ≤ absDiff (u₁ * v₁) (u₁ * v₂) + absDiff (u₁ * v₂) (u₂ * v₂) := by
    unfold absDiff
    split <;> split <;> split <;> omega
  rw [Nat.mul_add, Nat.add_comm (D * absDiff u₁ u₂)]
  exact Nat.le_trans htri (Nat.add_le_add h1 h2)

/-- **Global 2-Lipschitz continuity of credit on `[0, 1]^2`** (scaled by `D^2`):
    `|cr(q₁, p₁) - cr(q₂, p₂)| ≤ 2 * max(|q₁ - q₂|, |p₁ - p₂|)`. -/
theorem max_cr_lipschitz (D q₁ p₁ q₂ p₂ : Nat)
    (hq₁ : q₁ ≤ D) (hp₁ : p₁ ≤ D) (hp₂ : p₂ ≤ D) :
    absDiff (maxCrNum q₁ p₁) (maxCrNum q₂ p₂) ≤
    D * (max (absDiff q₁ q₂) (absDiff p₁ p₂) + absDiff p₁ p₂) := by
  unfold maxCrNum
  have hw : max q₁ p₁ ≤ D := Nat.max_le.mpr ⟨hq₁, hp₁⟩
  have hbase := absDiff_mul_le D (max q₁ p₁) p₁ (max q₂ p₂) p₂ hw hp₂
  have hmax := absDiff_max_le q₁ p₁ q₂ p₂
  exact Nat.le_trans hbase (Nat.mul_le_mul_left D (Nat.add_le_add_right hmax _))

/-- **Global 2-Lipschitz continuity of debit on `[0, 1]^2`** (scaled by `D^2`):
    `|db(q₁, p₁) - db(q₂, p₂)| ≤ 2 * max(|q₁ - q₂|, |p₁ - p₂|)`. -/
theorem max_db_lipschitz (D q₁ p₁ q₂ p₂ : Nat)
    (hq₁ : q₁ ≤ D) (hp₁ : p₁ ≤ D) :
    absDiff (maxDbNum D q₁ p₁) (maxDbNum D q₂ p₂) ≤
    D * (max (absDiff q₁ q₂) (absDiff p₁ p₂) + absDiff p₁ p₂) := by
  unfold maxDbNum
  have hw : max q₁ p₁ ≤ D := Nat.max_le.mpr ⟨hq₁, hp₁⟩
  have hsub_le : D - p₂ ≤ D := Nat.sub_le D p₂
  have hbase := absDiff_mul_le D (max q₁ p₁) (D - p₁) (max q₂ p₂) (D - p₂) hw hsub_le
  have hmax := absDiff_max_le q₁ p₁ q₂ p₂
  have hsub_diff : absDiff (D - p₁) (D - p₂) ≤ absDiff p₁ p₂ := by
    unfold absDiff
    split <;> split <;> omega
  exact Nat.le_trans hbase (Nat.mul_le_mul_left D (Nat.add_le_add hmax hsub_diff))

/-- **1-Lipschitz vanishing at the origin**: both credit and debit are bounded by `max(q, p)`. -/
theorem max_origin_1_lipschitz (D qn pn : Nat) (hq : qn ≤ D) (hp : pn ≤ D) :
    maxCrNum qn pn ≤ max qn pn * D ∧ maxDbNum D qn pn ≤ max qn pn * D := by
  have hcons := (max_conservation D qn pn hq hp).1
  omega

/-- The probabilistic-union exposure `w_union = q + p - q * p` also satisfies exact
    conservation, unbiasedness, vanishing at `(0, 0)`, and boundary agreement, and
    dominates `max(q, p)` everywhere on `[0, 1]^2` (so `max` is minimal/tightest). -/
theorem union_dominates_max_and_conserves (D qn pn : Nat) (hq : qn ≤ D) (hp : pn ≤ D) :
    max qn pn * D ≤ unionWeightNum D qn pn ∧
    unionWeightNum D qn pn ≤ D * D ∧
    unionCrNum D qn pn + unionDbNum D qn pn = unionWeightNum D qn pn * D ∧
    unionCrNum D qn pn * D = (unionCrNum D qn pn + unionDbNum D qn pn) * pn ∧
    unionCrNum D 0 0 = 0 ∧
    unionDbNum D 0 0 = 0 := by
  have h1 : qn * pn ≤ pn * D := by rw [Nat.mul_comm pn D]; exact Nat.mul_le_mul_right pn hq
  have h2 : qn * pn ≤ qn * D := Nat.mul_le_mul_left qn hp
  have hmax : max qn pn * D ≤ unionWeightNum D qn pn := by
    unfold unionWeightNum
    rcases Nat.le_total qn pn with h | h
    · rw [Nat.max_eq_right h]; omega
    · rw [Nat.max_eq_left h]; omega
  have hle : unionWeightNum D qn pn ≤ D * D := by
    unfold unionWeightNum
    have hsub1 : qn * D ≤ D * D := Nat.mul_le_mul_right D hq
    have hsub2 : pn * D ≤ D * D := Nat.mul_le_mul_right D hp
    have hdiff : (D - qn) * (D - pn) + (qn * D + pn * D - qn * pn) = D * D := by
      have ha : (D - qn) * D = D * D - qn * D := Nat.sub_mul D qn D
      have hb : (D - qn) * pn = D * pn - qn * pn := Nat.sub_mul D qn pn
      have hc : (D - qn) * (D - pn) = (D - qn) * D - (D - qn) * pn := Nat.mul_sub (D - qn) D pn
      rw [hc, ha, hb, Nat.mul_comm D pn]
      have hsub_le : pn * D - qn * pn ≤ D * D - qn * D := by
        rw [Nat.mul_comm pn D, ← Nat.sub_mul, ← Nat.sub_mul]
        exact Nat.mul_le_mul_left (D - qn) hp
      omega
    omega
  have hcons : unionCrNum D qn pn + unionDbNum D qn pn = unionWeightNum D qn pn * D := by
    unfold unionCrNum unionDbNum
    rw [← Nat.mul_add, Nat.add_sub_cancel' hp]
  have hunb : unionCrNum D qn pn * D = (unionCrNum D qn pn + unionDbNum D qn pn) * pn := by
    rw [hcons]
    unfold unionCrNum
    rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm pn D]
  refine ⟨hmax, hle, hcons, hunb, ?_, ?_⟩ <;> simp [unionCrNum, unionDbNum, unionWeightNum]

/-! ### Part 4: Discrete Integer Kernel Matching C23 / NVPTX / Python -/

/-- Quantized exposure in parts of `K`: `max(floor(held * K / W), floor(gave * K / fy))`. -/
def exposureK (K W fy held gave : Nat) : Nat :=
  let qk := if W = 0 then 0 else (held * K) / W
  let pk := if fy = 0 then 0 else (gave * K) / fy
  max qk pk

/-- Continuous quantized credit in parts of `K`. -/
def contCr (K W fy held gave : Nat) : Nat :=
  if fy = 0 then 0 else (exposureK K W fy held gave * gave) / fy

/-- Continuous quantized debit in parts of `K`. -/
def contDb (K W fy held gave : Nat) : Nat :=
  if fy = 0 then (if W = 0 then 0 else (held * K) / W)
  else (exposureK K W fy held gave * (fy - gave)) / fy

private theorem div_add_div_le (a b d : Nat) (hd : 0 < d) :
    a / d + b / d ≤ (a + b) / d := by
  rw [Nat.le_div_iff_mul_le hd, Nat.add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self a d) (Nat.div_mul_le_self b d)

/-- Discrete conservation: `contCr + contDb ≤ exposureK ≤ K` under floor rounding. -/
theorem cont_conservation (K W fy held gave : Nat)
    (hW : 0 < W) (hfy : 0 < fy) (hh : held ≤ W) (hg : gave ≤ fy) :
    exposureK K W fy held gave ≤ K ∧
    contCr K W fy held gave + contDb K W fy held gave ≤ exposureK K W fy held gave ∧
    contCr K W fy held gave + contDb K W fy held gave ≤ K := by
  have hqk : (held * K) / W ≤ K := by
    have : held * K ≤ K * W := by rw [Nat.mul_comm K W]; exact Nat.mul_le_mul_right K hh
    exact Nat.le_trans (Nat.div_le_div_right this) (Nat.le_of_eq (Nat.mul_div_cancel K hW))
  have hpk : (gave * K) / fy ≤ K := by
    have : gave * K ≤ K * fy := by rw [Nat.mul_comm K fy]; exact Nat.mul_le_mul_right K hg
    exact Nat.le_trans (Nat.div_le_div_right this) (Nat.le_of_eq (Nat.mul_div_cancel K hfy))
  have hwk : exposureK K W fy held gave ≤ K := by
    unfold exposureK
    simp only [Nat.ne_of_gt hW, Nat.ne_of_gt hfy, ↓reduceIte]
    exact Nat.max_le.mpr ⟨hqk, hpk⟩
  have hsum : contCr K W fy held gave + contDb K W fy held gave ≤ exposureK K W fy held gave := by
    unfold contCr contDb
    simp only [Nat.ne_of_gt hfy, ↓reduceIte]
    have h1 := div_add_div_le (exposureK K W fy held gave * gave)
      (exposureK K W fy held gave * (fy - gave)) fy hfy
    have h2 : exposureK K W fy held gave * gave + exposureK K W fy held gave * (fy - gave) =
        exposureK K W fy held gave * fy := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hg]
    rw [h2, Nat.mul_div_cancel _ hfy] at h1
    exact h1
  exact ⟨hwk, hsum, Nat.le_trans hsum hwk⟩

/-- Exact zero output when both `held = 0` and `gave = 0`. -/
theorem cont_zero (K W fy : Nat) :
    contCr K W fy 0 0 = 0 ∧ contDb K W fy 0 0 = 0 := by
  simp [contCr, contDb, exposureK]

/-- Counterfactual smooth bound (`held = 0`): total update never exceeds `floor(gave * K / fy)`. -/
theorem cont_cf_bound (K W fy gave : Nat) (hfy : 0 < fy) (hg : gave ≤ fy) :
    contCr K W fy 0 gave + contDb K W fy 0 gave ≤ (gave * K) / fy := by
  have hsum : contCr K W fy 0 gave + contDb K W fy 0 gave ≤ exposureK K W fy 0 gave := by
    unfold contCr contDb
    simp only [Nat.ne_of_gt hfy, ↓reduceIte]
    have h1 := div_add_div_le (exposureK K W fy 0 gave * gave)
      (exposureK K W fy 0 gave * (fy - gave)) fy hfy
    rw [← Nat.mul_add, Nat.add_sub_cancel' hg, Nat.mul_div_cancel _ hfy] at h1
    exact h1
  have hw : exposureK K W fy 0 gave = (gave * K) / fy := by
    unfold exposureK
    simp only [Nat.zero_mul, Nat.zero_div, ite_self, Nat.ne_of_gt hfy, ↓reduceIte,
      Nat.max_eq_right (Nat.zero_le _)]
  rw [hw] at hsum
  exact hsum

/-- Direct-hold smooth bound (`gave = 0`): credit is `0` and debit never exceeds `floor(held * K / W)`. -/
theorem cont_held_bound (K W fy held : Nat) (hW : 0 < W) :
    contCr K W fy held 0 = 0 ∧ contDb K W fy held 0 ≤ (held * K) / W := by
  by_cases hfy : fy = 0
  · subst hfy
    simp [contCr, contDb, Nat.ne_of_gt hW]
  · refine ⟨by simp [contCr, hfy], ?_⟩
    unfold contDb exposureK
    simp only [hfy, ↓reduceIte, Nat.ne_of_gt hW, Nat.zero_mul, Nat.zero_div,
      Nat.max_eq_left (Nat.zero_le _), Nat.sub_zero]
    rw [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hfy)]
    exact Nat.le_refl _

/-- Exact consistency of the `fy = 0` branch with the `gave = 0` limit. -/
theorem cont_fy_zero_consistent (K W held : Nat) :
    contCr K W 0 held 0 = 0 ∧
    contDb K W 0 held 0 = if W = 0 then 0 else (held * K) / W := by
  simp [contCr, contDb]

/-- Every intermediate product in the discrete kernel fits strictly below `2^49 < 2^64`. -/
theorem cont_no_u64_overflow (fy held gave : Nat)
    (hfy : fy ≤ 4294967296) (hh : held ≤ 4294967296) (hg : gave ≤ fy) :
    let K := 65536
    let W := 4294967296
    held * K < 18446744073709551616 ∧
    gave * K < 18446744073709551616 ∧
    exposureK K W fy held gave * gave < 18446744073709551616 ∧
    exposureK K W fy held gave * (fy - gave) < 18446744073709551616 := by
  have h1 : held * 65536 ≤ 4294967296 * 65536 := Nat.mul_le_mul_right 65536 hh
  have h2 : gave * 65536 ≤ 4294967296 * 65536 := Nat.mul_le_mul_right 65536 (Nat.le_trans hg hfy)
  have hwk : exposureK 65536 4294967296 fy held gave ≤ 65536 := by
    by_cases hfz : fy = 0
    · subst hfz
      have hg0 : gave = 0 := Nat.eq_zero_of_le_zero hg
      rw [hg0]
      unfold exposureK
      simp only [Nat.ne_of_gt (by decide : 0 < 4294967296), ↓reduceIte,
        Nat.max_eq_left (Nat.zero_le _)]
      omega
    · exact (cont_conservation 65536 4294967296 fy held gave
        (by decide) (Nat.pos_of_ne_zero hfz) hh hg).1
  have h3 : exposureK 65536 4294967296 fy held gave * gave ≤ 65536 * 4294967296 :=
    Nat.mul_le_mul hwk (Nat.le_trans hg hfy)
  have h4 : exposureK 65536 4294967296 fy held gave * (fy - gave) ≤ 65536 * 4294967296 :=
    Nat.mul_le_mul hwk (Nat.le_trans (Nat.sub_le fy gave) hfy)
  omega

/-- Every positive-debit miss strictly decreases a tube's hold ratio `carried / (carried + missed + K)`
    (cross-multiplied, zero division). -/
theorem tube_hold_decreases_on_miss (carried missed K db : Nat)
    (hc : 0 < carried) (hdb : 0 < db) :
    carried * (carried + missed + K) < carried * (carried + (missed + db) + K) := by
  exact Nat.mul_lt_mul_of_pos_left (by omega) hc

/-- **Exact Epoch 3.2 `RINGS.txt` witness verification** (`K = 2^16`, `W = 2^32`):
    - Step 2091 (`held = 0, gave = 462,741, fy = 4,294,967,296`):
      legacy slams `(cr = 7, db = 65,528)`, continuous yields `(cr = 0, db = 6)`.
    - Step 2085 / 8320 (`held = 65,535, gave = 0, fy = 4,294,901,760`):
      legacy slams `(cr = 0, db = 65,536)`, continuous yields `(cr = 0, db = 0)`. -/
theorem epoch32_witnesses :
    let K := 65536
    let W := 4294967296
    (oldCr K 4294967296 0 462741 = 7 ∧
     oldDb K 4294967296 0 462741 = 65528 ∧
     contCr K W 4294967296 0 462741 = 0 ∧
     contDb K W 4294967296 0 462741 = 6) ∧
    (oldCr K 4294901760 65535 0 = 0 ∧
     oldDb K 4294901760 65535 0 = 65536 ∧
     contCr K W 4294901760 65535 0 = 0 ∧
     contDb K W 4294901760 65535 0 = 0) := by
  decide

#print axioms toldSplitGen_eq
#print axioms toldSplit_eq_toldExact
#print axioms toldOld_le_toldExact
#print axioms toldOld_truncation_cliff
#print axioms toldExact_mono_f
#print axioms toldExact_mono_over
#print axioms toldExact_step_bound
#print axioms toldSplit_no_u64_overflow
#print axioms old_cf_unit_step_discontinuity
#print axioms old_held_unit_step_discontinuity
#print axioms sub_noise_tilt_flips_old_debit
#print axioms max_conservation
#print axioms max_unbiased_ratio
#print axioms max_vanishes_at_zero
#print axioms max_agrees_full_wave
#print axioms max_agrees_full_share
#print axioms max_cf_branch
#print axioms max_cr_mono_p
#print axioms max_cr_mono_q
#print axioms max_db_mono_q
#print axioms max_cr_lipschitz
#print axioms max_db_lipschitz
#print axioms max_origin_1_lipschitz
#print axioms union_dominates_max_and_conserves
#print axioms cont_conservation
#print axioms cont_zero
#print axioms cont_cf_bound
#print axioms cont_held_bound
#print axioms cont_fy_zero_consistent
#print axioms cont_no_u64_overflow
#print axioms tube_hold_decreases_on_miss
#print axioms epoch32_witnesses

end ContinuousCredit
