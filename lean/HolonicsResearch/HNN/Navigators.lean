import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-!
# A navigator is a dihedral word set at a landmark: what one walker and a table can write, where two walkers meet, and what a
# walker can save

A navigator `(t, a, d)` on level 0: when unit `t` arrives at place `p` it is set one place on from the last `a` before `p`, in
direction `d = ±1`, and walks one place a tick; the unit it stands on is a source a contact reads. Its read place at tick `q` is
`ν(q) = d·q + b` with `b` fixed by the landmark. The class `N(m, k)`: the next unit is a learned table of the units under `m`
navigators and the last `k` units written.

[proved-standard; formal-checked] What is proved.

1. **A navigator is a dihedral word** (`read_compose`, `set_at_landmark`): read maps `q ↦ d q + b`, `d = ±1`, compose as
   `(d₁, b₁)(d₂, b₂) = (d₁d₂, d₁b₂ + b₁)`: the shift by one a tick (forward) and the dilation by `−1` (back), the infinite
   dihedral group, with the translation pinned by the landmark.
2. **Two walkers** (`parallel_walkers_keep_their_offset`, `opposite_walkers_meet_iff`): walkers in one direction keep a
   constant offset and meet always or never; walkers in opposite directions meet where `2q = b₂ − b₁`, the fixed point of a
   reflection, which is a place when `b₂ − b₁` is even and an edge when it is odd.
3. **On a ring the switch opens once a lap exactly when the length is odd** (`odd_ring_meets_once`,
   `even_ring_splits_by_parity`, `ring_of_512`): on `ZMod N` with `N` odd, `2q = c` has exactly one solution; with `2 ∣ N`
   the pairs split by parity into two classes that never meet on a place. On the delay rings' 512 places a pair with odd
   separation never meets and a pair with even separation meets twice a lap. This is `switch_opens_once` with step two, and
   `switch_never_across_a_common_factor` with `g = 2`.
4. **The carry is one comparison** (`carry_is_one_comparison`): for a column sum `s ≤ 18` and carry `c ≤ 1`, the carry out
   is `1` exactly when the digit written, `(s + c) mod 10`, is less than `s`. Written bottom place first, the next digit is
   `(a_i + b_i + [y_(i−1) < a_(i−1) + b_(i−1)]) mod 10`: four navigators and the last unit, no held carry
   (`bottom_first_sum_step`). Written top place first, the same comparison needs the digit below, not yet written.
5. **Top place first is out of reach** (`carry_top_unbounded`): the carry into the top place is not a function of any set of
   fewer than `n` of the `n` column sums. A table sees one unit per navigator a tick, so no `N(m, k)` writes a sum top place
   first: the separating example.
6. **What a walker can save** (`saving_capped`): if the saving at a place is at most the news there and at most the spread
   of the unit the walker lands on, and zero outside the places its trigger's reach covers, the total saving is at most the
   sum over covered places of the smaller of the two.

Sources: the navigator definition is the PC lead's (December 6); the dihedral group, the Chinese remainder theorem and base-ten
addition `from training`. `Geometry/RingContact` holds `switch_opens_once`. Atlas `radix.silent-carry-smears-by-places-unwritten`
holds the measured face of item 5 in her writes of December 2.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.HNN.Navigators

open Finset

/-! ## 1. A navigator is a dihedral word -/

/-- [definition] The read place of a navigator with direction `d` and offset `b` at tick `q`. -/
def read (d b q : ℤ) : ℤ := d * q + b

/-- [proved-standard; formal-checked] Read maps compose as the dihedral group. -/
theorem read_compose (d₁ b₁ d₂ b₂ q : ℤ) :
    read d₁ b₁ (read d₂ b₂ q) = read (d₁ * d₂) (d₁ * b₂ + b₁) q := by
  unfold read; ring

/-- [proved-standard; formal-checked] Set at the landmark `ℓ` when the trigger arrives at `p`: one place on at tick `p`, then
one place a tick. -/
theorem set_at_landmark (d ℓ p q : ℤ) : read d (ℓ + d - d * p) q = ℓ + d * (q - p + 1) := by
  unfold read; ring

/-! ## 2. Two walkers -/

/-- [proved-standard; formal-checked] Walkers in one direction keep their offset. -/
theorem parallel_walkers_keep_their_offset (d b₁ b₂ q : ℤ) : read d b₁ q - read d b₂ q = b₁ - b₂ := by
  unfold read; ring

/-- [proved-standard; formal-checked] Walkers in opposite directions meet where `2q = b₂ − b₁`. -/
theorem opposite_walkers_meet_iff (b₁ b₂ q : ℤ) : read 1 b₁ q = read (-1) b₂ q ↔ 2 * q = b₂ - b₁ := by
  unfold read
  constructor <;> intro h <;> linarith

/-! ## 3. On a ring -/

/-- [proved-standard; formal-checked] **On a ring of odd length two opposite walkers meet exactly once a lap.** -/
theorem odd_ring_meets_once (N : ℕ) (hN : Odd N) (c : ZMod N) : ∃! q : ZMod N, 2 * q = c := by
  have hcop : Nat.Coprime 2 N := Nat.coprime_two_left.mpr hN
  set u := ZMod.unitOfCoprime 2 hcop
  have hu : (u : ZMod N) = 2 := by simp [u, ZMod.coe_unitOfCoprime]
  refine ⟨(↑u⁻¹ : ZMod N) * c, ?_, ?_⟩
  · show 2 * ((↑u⁻¹ : ZMod N) * c) = c
    rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
  · intro q hq
    have : (↑u⁻¹ : ZMod N) * (2 * q) = (↑u⁻¹ : ZMod N) * c := by rw [hq]
    rw [← hu, ← mul_assoc, Units.inv_mul, one_mul] at this
    exact this

/-- [proved-standard; formal-checked] **On a ring of even length a meeting needs an even separation.** -/
theorem even_ring_splits_by_parity (N : ℕ) (hN : 2 ∣ N) (q c : ZMod N) (h : 2 * q = c) :
    ZMod.castHom hN (ZMod 2) c = 0 := by
  rw [← h, map_mul]
  have : (ZMod.castHom hN (ZMod 2)) 2 = 0 := by
    rw [map_ofNat]; decide
  rw [this, zero_mul]

/-- [proved-standard; formal-checked] **The delay rings' 512 places**: an odd separation never meets; an even one meets twice a
lap (at `q` and `q + 256`). -/
theorem ring_of_512 :
    (¬ ∃ q : ZMod 512, 2 * q = 1) ∧ (2 * (0 : ZMod 512) = 0 ∧ 2 * (256 : ZMod 512) = 0 ∧ (256 : ZMod 512) ≠ 0) := by
  refine ⟨?_, by decide⟩
  rintro ⟨q, hq⟩
  have := even_ring_splits_by_parity 512 (by norm_num) q 1 hq
  revert this
  decide

/-! ## 4. The carry is one comparison -/

/-- [proved-standard; formal-checked] **The carry out is one comparison**: `1` exactly when the digit written is less than the
column sum. -/
theorem carry_is_one_comparison :
    ∀ s : Fin 19, ∀ c : Fin 2, ((s : ℕ) + c) / 10 = if ((s : ℕ) + c) % 10 < s then 1 else 0 := by
  decide

/-- [proved-standard; formal-checked] **Bottom place first, four navigators and the last unit write the sum.** With the
previous column `(a', b')`, its carry in `c'` and the digit `y' = (a' + b' + c') mod 10` already written, the next digit is
read from `(a, b, a', b', y')` alone. -/
theorem bottom_first_sum_step (a b a' b' : Fin 10) (c' : Fin 2) :
    let y' := ((a' : ℕ) + b' + c') % 10
    ((a : ℕ) + b + ((a' : ℕ) + b' + c') / 10) % 10 =
      ((a : ℕ) + b + (if y' < (a' : ℕ) + b' then 1 else 0)) % 10 := by
  intro y'
  have h := carry_is_one_comparison ⟨(a' : ℕ) + b', by omega⟩ c'
  simp only at h
  rw [h]

/-! ## 5. Top place first is out of reach -/

/-- [definition] The carry into place `i` from the column sums `s` below it, with `f` places left: the first column from the
top whose sum is not nine decides. -/
def carryFrom (s : ℕ → ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | i, f + 1 => if s i = 9 then carryFrom s (i + 1) f else decide (10 ≤ s i)

/-- [definition] Nines everywhere but `v` at place `j`. -/
def ninesWith (j v : ℕ) : ℕ → ℕ := Function.update (fun _ => 9) j v

theorem carryFrom_ninesWith (j v : ℕ) (hv : v ≠ 9) :
    ∀ f i, i ≤ j → j < i + f → carryFrom (ninesWith j v) i f = decide (10 ≤ v) := by
  intro f
  induction f with
  | zero => intro i h1 h2; omega
  | succ f ih =>
    intro i h1 h2
    simp only [carryFrom]
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · simp [ninesWith, hv]
    · have hs : ninesWith j v i = 9 := by
        simp [ninesWith, Function.update_of_ne (Nat.ne_of_lt hlt)]
      rw [if_pos hs]
      exact ih (i + 1) (by omega) (by omega)

/-- [proved-standard; formal-checked] **The carry into the top place is not read from fewer than all places.** For any set `S`
of fewer than `n` places there are two columns of sums that agree on `S` and carry differently into the top. -/
theorem carry_top_unbounded (n : ℕ) (S : Finset ℕ) (hS : S.card < n) :
    ∃ s s' : ℕ → ℕ, (∀ i ∈ S, s i = s' i) ∧ carryFrom s 0 n ≠ carryFrom s' 0 n := by
  obtain ⟨j, hj, hjS⟩ := exists_mem_notMem_of_card_lt_card (s := S) (t := range n) (by simpa using hS)
  have hjn : j < n := mem_range.mp hj
  refine ⟨ninesWith j 10, ninesWith j 8, ?_, ?_⟩
  · intro i hi
    have hij : i ≠ j := fun h => hjS (h ▸ hi)
    simp [ninesWith, Function.update_of_ne hij]
  · rw [carryFrom_ninesWith j 10 (by norm_num) n 0 (Nat.zero_le j) (by omega),
      carryFrom_ninesWith j 8 (by norm_num) n 0 (Nat.zero_le j) (by omega)]
    decide

/-! ## 6. What a walker can save -/

/-- [proved-standard; formal-checked] **The saving is capped by the news its reach covers and by the spread of what it reads.** -/
theorem saving_capped (P cov : Finset ℕ) (I h H : ℕ → ℝ) (hI0 : ∀ q, q ∉ cov → I q = 0)
    (hIh : ∀ q, I q ≤ h q) (hIH : ∀ q, I q ≤ H q) :
    ∑ q ∈ P, I q ≤ ∑ q ∈ P ∩ cov, min (h q) (H q) := by
  rw [← sum_filter_add_sum_filter_not P (· ∈ cov)]
  have h0 : ∑ q ∈ P.filter (fun q => q ∉ cov), I q = 0 :=
    sum_eq_zero (fun q hq => hI0 q (mem_filter.mp hq).2)
  rw [h0, add_zero, filter_mem_eq_inter]
  exact sum_le_sum (fun q _ => le_min (hIh q) (hIH q))

end Holonics.HNN.Navigators
