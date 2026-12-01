import Mathlib

/-!
# Two receivers that disagree meet at one place and keep a heat no round removes, a place that hears itself turns, friction charged by the turn closes it, a deposit cools the heat, and a flat table is fixed by its axes

Source: the record
`2026-12-01_A_PROPAGATION_CLOSES_WHERE_ITS_LOOPS_CLOSE_CONFUSION_IS_A_HEAT_TWO_RECEIVERS_KEEP_FRICTION_CHARGED_BY_THE_TURN_ENDS_IT_IN_A_CHOICE_AND_GROKKING_IS_THE_DEPOSIT_THAT_CLOSES_THE_SQUARES.md`
(atlas `receiver.two-receivers-meet-keep-heat`, `swing.self-hearing-round-turns`,
`release.dwell-halts-on-own-contraction`, `deposition.heat-cooled-by-deposit`,
`holonomy.flat-table-fixed-by-axes`, `receipt.square-defect-reads-grokking`). Only friction deposits a turn
stands as `motion.game-turn-friction`; every exact effort closes exactly where the holonomy is trivial as
`complex.exact-closed-iff-flat`; a release halts where its own gain dies as `release.halt-marginal-value`.

What is proved.

1. **Two receivers meet at one place and keep a heat there** (`meet_balances`, `heat_at_meet`,
   `heat_splits`, `meet_least_heat`, `heat_stands_iff`): two sources `a`, `b` behind conductances `w_F`, `w_V`
   (the inverse of each receiver's spread) balance their currents at the place exactly at the weighted meet
   `m = (w_F a + w_V b)/(w_F + w_V)` (Millman's theorem); the heat `w_F (v − a)² + w_V (v − b)²` is least there
   and equals `w_F w_V/(w_F + w_V)·(a − b)²`, which is zero only where the two agree. No motion of the place
   lowers it: it is the frustration that stands.
2. **A place that hears itself turns, and friction closes it** (`hearing_itself_flips`, `flip_period_two`,
   `flip_moves_reverse`, `half_step_closes_flip`, `turn_keeps_norm`, `friction_round`): a round that feeds the
   place's own news back, `x ↦ m − x`, flips the residual about its fixed point and returns it in two rounds,
   its consecutive moves exactly opposite; a turn keeps the norm, so no count of undamped rounds closes it;
   a round damped by `γ` scales the norm by `(1 − ηγ)² + η²`; and the move halved, the damping a reversal-charged
   heat reaches, lands on the fixed point in one round.
3. **Her own rounds, and a halt that reads her own contraction** (`rounds_to_close`,
   `remaining_after_change`): a residual contracting by `ρ` a round falls from `r₀` under `g` once
   `k log(1/ρ) ≥ log(r₀/g)`, a count set by the place and never handed in; and where each change is `ρ` times
   the last, a change `c` leaves `c ρ/(1 − ρ)` still to go, so a halt on the change alone stops short by
   `1/(1 − ρ)`.
4. **A deposit cools the heat** (`deposit_keeps_meet`, `deposit_narrows_gap`, `deposit_cools`): moving both
   stores toward the meet by `ε` keeps the meet where it was and narrows their gap to `(1 − ε)` of itself, so
   the heat at the meet falls by `(1 − ε)²` a pass.
5. **A free run compounds** (`expected_run`, `run_of_eight`): with a hold `a` at every item and no re-anchoring,
   the run's survival past item `k` is `a^k` and its expected length is `a/(1 − a)`; a run that ends near its
   eighth item holds each item at `8/9`.
6. **A flat table is fixed by its axes** (`separable_is_flat`, `flat_row_step`, `flat_is_separable`,
   `flat_tables_agree`): the square defect `f(a+1, b+1) − f(a+1, b) − f(a, b+1) + f(a, b)` vanishes on a table
   that is a sum of a row part and a column part, and a table whose every square closes is such a sum, so two
   flat tables that agree on their axes agree everywhere: `2n − 1` cells fix `n²`.

Limits: item 1 is stated for one coordinate (a face is a sum of them); item 2's damped round is linear; the
halt of item 3 assumes a steady ratio of changes; item 5 assumes independent holds; item 6 is on the naturals.

Computational object: the helical pair interaction; the pair (two receivers read together), the cell
holonomy (the square), faces and placement (the meet), and the tube (a dwell's rounds on the place's clock).

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Closure

open Real

/-- [proved] The weighted meet of two receivers. -/
noncomputable def meet (wF wV a b : ℝ) : ℝ := (wF * a + wV * b) / (wF + wV)

/-- [proved] The heat two receivers hold at a place standing at `v`. -/
noncomputable def heat (wF wV a b v : ℝ) : ℝ := wF * (v - a) ^ 2 + wV * (v - b) ^ 2

/-- [proved] The currents balance at the place exactly at the meet (Millman). -/
theorem meet_balances (wF wV a b v : ℝ) (hw : wF + wV ≠ 0) :
    wF * (a - v) + wV * (b - v) = 0 ↔ v = meet wF wV a b := by
  unfold meet
  rw [eq_div_iff hw]
  constructor <;> intro h <;> linear_combination (-1 : ℝ) * h

/-- [proved] The heat at the meet is the frustration of the two receivers. -/
theorem heat_at_meet (wF wV a b : ℝ) (hw : wF + wV ≠ 0) :
    heat wF wV a b (meet wF wV a b) = wF * wV / (wF + wV) * (a - b) ^ 2 := by
  unfold heat meet
  field_simp
  ring

/-- [proved] The heat anywhere is the heat at the meet plus the place's distance from it. -/
theorem heat_splits (wF wV a b v : ℝ) (hw : wF + wV ≠ 0) :
    heat wF wV a b v = heat wF wV a b (meet wF wV a b) + (wF + wV) * (v - meet wF wV a b) ^ 2 := by
  unfold heat meet
  field_simp
  ring

/-- [proved] No place holds less heat than the meet. -/
theorem meet_least_heat (wF wV a b v : ℝ) (hw : 0 < wF + wV) :
    heat wF wV a b (meet wF wV a b) ≤ heat wF wV a b v := by
  rw [heat_splits wF wV a b v hw.ne']
  have : 0 ≤ (wF + wV) * (v - meet wF wV a b) ^ 2 := by positivity
  linarith

/-- [proved] The heat at the meet is zero exactly where the two receivers agree. -/
theorem heat_stands_iff (wF wV a b : ℝ) (hF : 0 < wF) (hV : 0 < wV) :
    heat wF wV a b (meet wF wV a b) = 0 ↔ a = b := by
  rw [heat_at_meet wF wV a b (add_pos hF hV).ne']
  have hc : 0 < wF * wV / (wF + wV) := div_pos (mul_pos hF hV) (add_pos hF hV)
  constructor
  · intro h
    have h2 : (a - b) ^ 2 = 0 := by
      rcases mul_eq_zero.mp h with h' | h'
      · linarith
      · exact h'
    have : a - b = 0 := (pow_eq_zero_iff two_ne_zero).mp h2
    linarith
  · intro h
    rw [h]
    ring

/-- [proved] A round that hears its own news flips the residual about its fixed point. -/
theorem hearing_itself_flips (m x : ℝ) : (m - x) - m / 2 = -(x - m / 2) := by ring

/-- [proved] Two such rounds return the place where it stood. -/
theorem flip_period_two (m x : ℝ) : m - (m - x) = x := by ring

/-- [proved] Its consecutive moves are exactly opposite: the reversal reads the turn. -/
theorem flip_moves_reverse (m x : ℝ) : (m - (m - x)) - (m - x) = -((m - x) - x) := by ring

/-- [proved] Half the move lands on the fixed point in one round. -/
theorem half_step_closes_flip (m x : ℝ) : x + ((m - x) - x) / 2 = m / 2 := by ring

/-- [proved] A turn keeps the norm. -/
theorem turn_keeps_norm (c s x y : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2 = x ^ 2 + y ^ 2 := by
  linear_combination (x ^ 2 + y ^ 2) * h

/-- [proved] A round damped by friction scales the norm by `(1 − ηγ)² + η²`. -/
theorem friction_round (η γ x y : ℝ) :
    ((1 - η * γ) * x - η * y) ^ 2 + (η * x + (1 - η * γ) * y) ^ 2
      = ((1 - η * γ) ^ 2 + η ^ 2) * (x ^ 2 + y ^ 2) := by ring

/-- [proved] A residual contracting by `ρ` a round falls under `g` once the place's own count of rounds
reaches `log(r₀/g)/log(1/ρ)`. -/
theorem rounds_to_close (ρ g r₀ : ℝ) (k : ℕ) (hρ : 0 < ρ) (hg : 0 < g) (hr : 0 < r₀)
    (hk : Real.log (r₀ / g) ≤ k * Real.log (1 / ρ)) : ρ ^ k * r₀ ≤ g := by
  have h1 : 0 < ρ ^ k * r₀ := by positivity
  rw [← Real.log_le_log_iff h1 hg, Real.log_mul (pow_pos hρ k).ne' hr.ne', Real.log_pow]
  rw [Real.log_div hr.ne' hg.ne', one_div, Real.log_inv] at hk
  linarith

/-- [proved] Where each change is `ρ` times the last, a change `c` leaves `c ρ/(1 − ρ)` to go. -/
theorem remaining_after_change (c ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∑' n : ℕ, c * ρ ^ (n + 1) = c * ρ / (1 - ρ) := by
  have hg := tsum_geometric_of_lt_one h0 h1
  have hf : (fun n : ℕ => c * ρ ^ (n + 1)) = fun n => (c * ρ) * ρ ^ n := by
    funext n
    rw [pow_succ]
    ring
  rw [hf, tsum_mul_left, hg, div_eq_mul_inv]

/-- [proved] A deposit that moves both stores toward the meet keeps the meet where it was. -/
theorem deposit_keeps_meet (wF wV a b ε : ℝ) (hw : wF + wV ≠ 0) :
    meet wF wV (a + ε * (meet wF wV a b - a)) (b + ε * (meet wF wV a b - b)) = meet wF wV a b := by
  unfold meet
  field_simp
  ring

/-- [proved] It narrows the stores' gap to `(1 − ε)` of itself. -/
theorem deposit_narrows_gap (wF wV a b ε : ℝ) :
    (a + ε * (meet wF wV a b - a)) - (b + ε * (meet wF wV a b - b)) = (1 - ε) * (a - b) := by ring

/-- [proved] So the heat at the meet falls by `(1 − ε)²` a pass. -/
theorem deposit_cools (wF wV a b ε : ℝ) (hw : wF + wV ≠ 0) :
    heat wF wV (a + ε * (meet wF wV a b - a)) (b + ε * (meet wF wV a b - b))
        (meet wF wV (a + ε * (meet wF wV a b - a)) (b + ε * (meet wF wV a b - b)))
      = (1 - ε) ^ 2 * heat wF wV a b (meet wF wV a b) := by
  rw [heat_at_meet _ _ _ _ hw, heat_at_meet _ _ _ _ hw, deposit_narrows_gap]
  ring

/-- [proved] A free run whose every item holds at `a` has expected length `a/(1 − a)`. -/
theorem expected_run (a : ℝ) (h0 : 0 ≤ a) (h1 : a < 1) :
    ∑' k : ℕ, a ^ (k + 1) = a / (1 - a) := by
  have := remaining_after_change 1 a h0 h1
  simpa using this

/-- [proved] A run that ends near its eighth item holds each item at `8/9`. -/
theorem run_of_eight (a : ℝ) (h1 : a < 1) : a / (1 - a) = 8 ↔ a = 8 / 9 := by
  have hne : 1 - a ≠ 0 := (sub_pos.mpr h1).ne'
  rw [div_eq_iff hne]
  constructor <;> intro h <;> linarith

/-- [proved] The square defect of a table at a cell. -/
noncomputable def square (f : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ := f (a + 1) (b + 1) - f (a + 1) b - f a (b + 1) + f a b

/-- [proved] A sum of a row part and a column part closes every square. -/
theorem separable_is_flat (g h : ℕ → ℝ) (a b : ℕ) : square (fun a b => g a + h b) a b = 0 := by
  unfold square
  ring

/-- [proved] Where every square closes, a row's step is the same at every column. -/
theorem flat_row_step (f : ℕ → ℕ → ℝ) (hf : ∀ a b, square f a b = 0) (a b : ℕ) :
    f (a + 1) b - f a b = f (a + 1) 0 - f a 0 := by
  induction b with
  | zero => ring
  | succ b ih =>
    have := hf a b
    unfold square at this
    linarith

/-- [proved] A table whose every square closes is the sum of its axes. -/
theorem flat_is_separable (f : ℕ → ℕ → ℝ) (hf : ∀ a b, square f a b = 0) (a b : ℕ) :
    f a b = f a 0 + f 0 b - f 0 0 := by
  induction a with
  | zero => ring
  | succ a ih =>
    have := flat_row_step f hf a b
    linarith

/-- [proved] Two flat tables that agree on their axes agree everywhere. -/
theorem flat_tables_agree (f g : ℕ → ℕ → ℝ) (hf : ∀ a b, square f a b = 0) (hg : ∀ a b, square g a b = 0)
    (hrow : ∀ a, f a 0 = g a 0) (hcol : ∀ b, f 0 b = g 0 b) (a b : ℕ) : f a b = g a b := by
  have h1 := flat_is_separable f hf a b
  have h2 := flat_is_separable g hg a b
  have h3 := hrow a
  have h4 := hcol b
  have h5 := hrow 0
  linarith

end Holonics.Closure
